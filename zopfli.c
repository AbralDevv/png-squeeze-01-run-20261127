// zopfli.c — Clean-room optimal-parse DEFLATE (Zopfli-concept) C N-API addon for png-squeeze.
//
// Features:
//   - Multi-hash sliding-window match finder (3/4/6-byte hashes + same-byte & bpp-repeat
//     run hashes + O(1) PNG-stride probes at 1, bpp, 2..3*bpp, rowBytes+-bpp, 2/3/4/8*rowBytes)
//     with mathematically exact head4->head6 handoff once match length >= 6.
//   - Compact 32-bit packed per-distance-symbol match cache (exact Pareto frontier across all
//     30 distance symbols without dropping popular long-distance stride matches).
//   - Full exact forward DP over all match lengths 3..258 (32-bit costs + packed path, exact
//     Pareto pruning across all distance symbols, lossless same-distance run258 fast path).
//   - Multi-basin iterative cost optimization (lazy-LZ77 basin, raw-literal basin, EM smoothing
//     with deterministic xorshift32 perturbation, exact Huffman-length polish).
//   - Exact Package-Merge length-limited Huffman (max 15 bits LL/D, max 7 bits CL, complete CL
//     tree guarantee) with multi-strength RLE count smoothing + optimal 2-pass DP RLE header.
//   - Block splitting: filter-band + content-transition seed splits, greedy max-gain 15-point
//     narrowing search + boundary snap, prefix-sum all-pairs embedded 2-cut AND exact M=24 1D
//     optimal partition DP (immune to greedy 1-cut traps on alternating multi-band layouts),
//     post-DP sub-block split + sub-block re-DP, adjacent boundary refinement, and exact merge.
//   - 100% deterministic: zero clock, zero rand(), zero threads, zero libm dependency.
//   - Memory-guarded: bounded chunk allocations, checked malloc/realloc, throws JS error on limit/OOM.
//
// Build:
//   gcc -O3 -DNODE_ADDON -shared -fPIC -I/usr/include/node -o zopfli.node zopfli.c && strip --strip-unneeded zopfli.node

#include <limits.h>
#include <malloc.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef __SSE2__
#include <emmintrin.h>
#endif

#define OK 0
#define ERR_OOM (-1)
#define ERR_LIMIT (-2)
#define ERR_BADARG (-3)

// Hard safety caps (handles 1280x720 RGBA = 3.7 MB easily; guards absurd inputs against OOM)
#define MAX_INPUT_BYTES (32U * 1024U * 1024U)
#define MAX_BLOCK_BYTES 524288
#define WIN_SIZE 32768
#define WIN_MASK 32767
#define H3_BITS 15
#define H3_SIZE (1 << H3_BITS)
#define H3_MASK (H3_SIZE - 1)
#define H4_BITS 16
#define H4_SIZE (1 << H4_BITS)
#define H4_MASK (H4_SIZE - 1)
#define H6_BITS 17
#define H6_SIZE (1 << H6_BITS)
#define H6_MASK (H6_SIZE - 1)

#define COST_SCALE 128
#define DP_INF 0x7fffffffU
#define BITS_INF ((int64_t)1 << 58)

// Packed match representation (28 bits in uint32_t):
//   bits  0..14: dist - 1  (0..32767 => dist 1..32768)
//   bits 15..22: len - 3   (0..255   => len 3..258)
//   bits 23..27: dSym      (0..29)
#define PACK_MATCH(len, dist, ds) \
  (((uint32_t)(ds) << 23) | ((uint32_t)((len) - 3) << 15) | (uint32_t)((dist) - 1))
#define M_DIST(m) (((m) & 0x7fffU) + 1U)
#define M_LEN(m) ((((m) >> 15) & 0xffU) + 3U)
#define M_DSYM(m) (((m) >> 23) & 0x1fU)

// Packed DP path: low 16 bits = len (1..258), high 16 bits = dist (0..32768)
#define PACK_PATH(len, dist) (((uint32_t)(dist) << 16) | (uint32_t)(len))

static void tune_alloc(void) {
  mallopt(M_MMAP_THRESHOLD, 1 << 26);
  mallopt(M_TRIM_THRESHOLD, 1 << 26);
}

// ---------------------------------------------------------------- deterministic math (no libm)

static double fast_log2(double x) {
  if (x <= 0.0) return 0.0;
  uint64_t u;
  memcpy(&u, &x, sizeof(u));
  int exp = (int)((u >> 52) & 0x7ffU) - 1023;
  u = (u & 0x000fffffffffffffULL) | 0x3ff0000000000000ULL;
  double m;
  memcpy(&m, &u, sizeof(m));
  if (m > 1.4142135623730951) {
    m *= 0.5;
    exp++;
  }
  double t = (m - 1.0) / (m + 1.0);
  double t2 = t * t;
  double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 +
                t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0)))));
  return (double)exp + (2.0 * t * poly) * 1.44269504088896340736;
}

static double fast_sqrt(double x) {
  if (x <= 0.0) return 0.0;
  uint64_t u;
  memcpy(&u, &x, sizeof(u));
  u = (u >> 1) + 0x1ff8000000000000ULL;
  double g;
  memcpy(&g, &u, sizeof(g));
  for (int i = 0; i < 6; i++) g = 0.5 * (g + x / g);
  return g;
}

static inline uint32_t round_u32(double x) {
  if (x <= 0.0) return 0;
  return (uint32_t)(x + 0.5);
}

// ---------------------------------------------------------------- static DEFLATE tables

static const int LEN_BASE[29] = {
  3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258
};
static const uint8_t LEN_EXTRA[29] = {
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0
};
static const int DIST_BASE[30] = {
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577
};
static const uint8_t DIST_EXTRA[30] = {
  0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13
};
static const uint8_t CL_ORDER[19] = {
  16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15
};

static uint16_t LEN_TO_SYM[259];
static uint8_t LEN_TO_EXTRA[259];
static uint8_t LEN_TO_EVAL[259];
static uint8_t DIST_TO_SYM[32769];
static uint8_t DIST_TO_EXTRA[32769];
static uint16_t DIST_TO_EVAL[32769];
static uint8_t FIXED_LL_LENS[288];
static uint8_t FIXED_D_LENS[32];
static uint16_t FIXED_LL_CODES[288];
static uint16_t FIXED_D_CODES[32];
static uint16_t REV15[32768];
static uint8_t RES_BIN16[256];
static int g_tables_ready = 0;

static void build_canonical_codes(const uint8_t *lens, int count, uint16_t *out_codes) {
  int bl_count[16];
  memset(bl_count, 0, sizeof(bl_count));
  for (int i = 0; i < count; i++) {
    if (lens[i] > 0) bl_count[lens[i]]++;
  }
  int next_code[16];
  int code = 0;
  next_code[0] = 0;
  for (int bits = 1; bits <= 15; bits++) {
    code = (code + bl_count[bits - 1]) << 1;
    next_code[bits] = code;
  }
  for (int i = 0; i < count; i++) {
    uint8_t l = lens[i];
    out_codes[i] = l > 0 ? (uint16_t)(REV15[next_code[l]++] >> (15 - l)) : 0;
  }
}

static void init_tables(void) {
  if (g_tables_ready) return;
  for (int s = 0; s < 29; s++) {
    int base = LEN_BASE[s];
    uint8_t eb = LEN_EXTRA[s];
    int nb = s < 28 ? LEN_BASE[s + 1] : 259;
    for (int l = base; l < nb; l++) {
      LEN_TO_SYM[l] = (uint16_t)(257 + s);
      LEN_TO_EXTRA[l] = eb;
      LEN_TO_EVAL[l] = (uint8_t)(l - base);
    }
  }
  LEN_TO_SYM[258] = 285;
  LEN_TO_EXTRA[258] = 0;
  LEN_TO_EVAL[258] = 0;

  for (int s = 0; s < 30; s++) {
    int base = DIST_BASE[s];
    uint8_t eb = DIST_EXTRA[s];
    int nb = s < 29 ? DIST_BASE[s + 1] : 32769;
    for (int d = base; d < nb; d++) {
      DIST_TO_SYM[d] = (uint8_t)s;
      DIST_TO_EXTRA[d] = eb;
      DIST_TO_EVAL[d] = (uint16_t)(d - base);
    }
  }

  for (int i = 0; i <= 143; i++) FIXED_LL_LENS[i] = 8;
  for (int i = 144; i <= 255; i++) FIXED_LL_LENS[i] = 9;
  for (int i = 256; i <= 279; i++) FIXED_LL_LENS[i] = 7;
  for (int i = 280; i <= 287; i++) FIXED_LL_LENS[i] = 8;
  memset(FIXED_D_LENS, 5, 32);

  for (int i = 0; i < 32768; i++) {
    int x = i, r = 0;
    for (int b = 0; b < 15; b++) {
      r = (r << 1) | (x & 1);
      x >>= 1;
    }
    REV15[i] = (uint16_t)r;
  }
  build_canonical_codes(FIXED_LL_LENS, 288, FIXED_LL_CODES);
  build_canonical_codes(FIXED_D_LENS, 32, FIXED_D_CODES);

  for (int v = 0; v < 256; v++) {
    int a = v < 128 ? v : 256 - v;
    int b;
    if (a == 0) b = 0;
    else if (a == 1) b = 1;
    else if (a == 2) b = 2;
    else if (a <= 4) b = 3;
    else if (a <= 7) b = 4;
    else if (a <= 11) b = 5;
    else if (a <= 16) b = 6;
    else if (a <= 24) b = 7;
    else if (a <= 34) b = 8;
    else if (a <= 48) b = 9;
    else if (a <= 64) b = 10;
    else if (a <= 82) b = 11;
    else if (a <= 100) b = 12;
    else if (a <= 114) b = 13;
    else if (a <= 123) b = 14;
    else b = 15;
    RES_BIN16[v] = (uint8_t)b;
  }
  g_tables_ready = 1;
}

static uint32_t calc_adler32(const uint8_t *buf, size_t len) {
  uint32_t a = 1, b = 0;
  size_t i = 0;
  while (i < len) {
    size_t end = i + 5552 < len ? i + 5552 : len;
    for (; i < end; i++) {
      a += buf[i];
      b += a;
    }
    a %= 65521U;
    b %= 65521U;
  }
  return (b << 16) | a;
}

// ---------------------------------------------------------------- Package-Merge Huffman

#define PM_MAX_N 288
#define PM_STRIDE (PM_MAX_N * 2)

static void build_huffman(const int32_t *freqs, int n, int max_bits, uint8_t *out_lens) {
  memset(out_lens, 0, (size_t)n);
  int leaf_sym[PM_MAX_N];
  uint64_t leaf_freq[PM_MAX_N];
  int m = 0;
  for (int i = 0; i < n; i++) {
    if (freqs[i] > 0) {
      leaf_sym[m] = i;
      leaf_freq[m] = (uint64_t)freqs[i];
      m++;
    }
  }
  if (m == 0) return;
  if (m == 1) {
    out_lens[leaf_sym[0]] = 1;
    return;
  }
  if (m == 2) {
    out_lens[leaf_sym[0]] = 1;
    out_lens[leaf_sym[1]] = 1;
    return;
  }

  for (int i = 1; i < m; i++) {
    uint64_t f = leaf_freq[i];
    int s = leaf_sym[i];
    int j = i - 1;
    while (j >= 0 && (leaf_freq[j] > f || (leaf_freq[j] == f && leaf_sym[j] > s))) {
      leaf_freq[j + 1] = leaf_freq[j];
      leaf_sym[j + 1] = leaf_sym[j];
      j--;
    }
    leaf_freq[j + 1] = f;
    leaf_sym[j + 1] = s;
  }

  uint64_t cur_w[PM_STRIDE];
  uint64_t next_w[PM_STRIDE];
  uint64_t pkg_w[PM_MAX_N];
  uint16_t leaf_count_at[16][PM_STRIDE];

  for (int i = 0; i < m; i++) {
    cur_w[i] = leaf_freq[i];
    leaf_count_at[0][i + 1] = (uint16_t)(i + 1);
  }
  int cur_len = m;
  int limit = 2 * m - 2;
  for (int d = 1; d < max_bits; d++) {
    int num_pkg = cur_len >> 1;
    for (int p = 0; p < num_pkg; p++) pkg_w[p] = cur_w[p * 2] + cur_w[p * 2 + 1];
    leaf_count_at[d][0] = 0;
    int li = 0, pi = 0, out_idx = 0;
    while (out_idx < limit && (li < m || pi < num_pkg)) {
      if (pi >= num_pkg || (li < m && leaf_freq[li] <= pkg_w[pi])) {
        next_w[out_idx] = leaf_freq[li++];
      } else {
        next_w[out_idx] = pkg_w[pi++];
      }
      out_idx++;
      leaf_count_at[d][out_idx] = (uint16_t)li;
    }
    memcpy(cur_w, next_w, (size_t)out_idx * sizeof(uint64_t));
    cur_len = out_idx;
  }

  int k = limit;
  for (int d = max_bits - 1; d >= 0; d--) {
    int num_leaves = (d == 0) ? k : (int)leaf_count_at[d][k];
    for (int j = 0; j < num_leaves; j++) out_lens[leaf_sym[j]]++;
    k = (k - num_leaves) << 1;
    if (k == 0) break;
  }
}

// Ensure a CL tree (RFC 1951 CODES table) is always complete (never a 1-symbol incomplete tree).
static void build_cl_huffman(const int32_t *cl_freq, uint8_t *cl_lens) {
  build_huffman(cl_freq, 19, 7, cl_lens);
  int nz = 0, only_sym = -1;
  for (int i = 0; i < 19; i++) {
    if (cl_lens[i] > 0) {
      nz++;
      only_sym = i;
    }
  }
  if (nz == 1) {
    int dummy = (only_sym == 0) ? 1 : 0;
    cl_lens[dummy] = 1;
  } else if (nz == 0) {
    cl_lens[0] = 1;
    cl_lens[1] = 1;
  }
}

// ---------------------------------------------------------------- Dynamic header RLE + optimal DP

typedef struct {
  int bits;
  int hlit;
  int hdist;
  int hclen;
  int rle_len;
  uint8_t cl_lens[19];
  uint8_t rle_sym[320];
  uint8_t rle_extra[320];
} DynHeader;

static int encode_rle_greedy(const uint8_t *comb, int len, int use16, int use_zero,
                             uint8_t *out_rle, uint8_t *out_extra, int32_t *out_freq) {
  memset(out_freq, 0, 19 * sizeof(int32_t));
  int n = 0, i = 0;
  while (i < len) {
    uint8_t v = comb[i];
    int run = 1;
    while (i + run < len && comb[i + run] == v) run++;
    if (v == 0 && use_zero && run >= 3) {
      int rem = run;
      while (rem >= 3) {
        if (rem >= 11) {
          int take = rem > 138 ? 138 : rem;
          if (rem - take > 0 && rem - take < 3) take = rem - 3;
          out_rle[n] = 18;
          out_extra[n] = (uint8_t)(take - 11);
          out_freq[18]++;
          n++;
          rem -= take;
        } else {
          out_rle[n] = 17;
          out_extra[n] = (uint8_t)(rem - 3);
          out_freq[17]++;
          n++;
          rem = 0;
        }
      }
      while (rem-- > 0) {
        out_rle[n] = 0;
        out_extra[n] = 0;
        out_freq[0]++;
        n++;
      }
    } else if (v != 0 && use16 && run >= 4) {
      out_rle[n] = v;
      out_extra[n] = 0;
      out_freq[v]++;
      n++;
      int rem = run - 1;
      while (rem >= 3) {
        int take = rem > 6 ? 6 : rem;
        if (rem - take > 0 && rem - take < 3) take = rem - 3;
        out_rle[n] = 16;
        out_extra[n] = (uint8_t)(take - 3);
        out_freq[16]++;
        n++;
        rem -= take;
      }
      while (rem-- > 0) {
        out_rle[n] = v;
        out_extra[n] = 0;
        out_freq[v]++;
        n++;
      }
    } else {
      for (int k = 0; k < run; k++) {
        out_rle[n] = v;
        out_extra[n] = 0;
        out_freq[v]++;
        n++;
      }
    }
    i += run;
  }
  return n;
}

static int eval_cl_bits(const int32_t *cl_freq, uint8_t *cl_lens, int *out_hclen) {
  build_cl_huffman(cl_freq, cl_lens);
  int hclen = 19;
  while (hclen > 4 && cl_lens[CL_ORDER[hclen - 1]] == 0) hclen--;
  int bits = 14 + 3 * hclen;
  for (int s = 0; s < 19; s++) {
    int f = cl_freq[s];
    if (f > 0) {
      bits += f * (int)cl_lens[s];
      if (s == 16) bits += f * 2;
      else if (s == 17) bits += f * 3;
      else if (s == 18) bits += f * 7;
    }
  }
  *out_hclen = hclen;
  return bits;
}

static int encode_rle_dp(const uint8_t *comb, int len, const uint8_t *seed_cl_lens,
                         uint8_t *out_rle, uint8_t *out_extra, int32_t *out_freq) {
  int cost_sym[19];
  for (int s = 0; s < 19; s++) cost_sym[s] = seed_cl_lens[s] > 0 ? (int)seed_cl_lens[s] : 8;
  int dp[321];
  uint8_t prev_sym[321];
  uint8_t prev_step[321];
  for (int i = 0; i <= len; i++) dp[i] = 100000000;
  dp[0] = 0;

  for (int i = 0; i < len; i++) {
    int c0 = dp[i];
    if (c0 >= 100000000) continue;
    uint8_t v = comb[i];
    int cl = c0 + cost_sym[v];
    if (cl < dp[i + 1]) {
      dp[i + 1] = cl;
      prev_sym[i + 1] = v;
      prev_step[i + 1] = 1;
    }
    if (i > 0 && v == comb[i - 1]) {
      int maxr = 0;
      while (maxr < 6 && i + maxr < len && comb[i + maxr] == v) maxr++;
      int c16 = c0 + cost_sym[16] + 2;
      for (int r = 3; r <= maxr; r++) {
        if (c16 < dp[i + r]) {
          dp[i + r] = c16;
          prev_sym[i + r] = 16;
          prev_step[i + r] = (uint8_t)r;
        }
      }
    }
    if (v == 0) {
      int maxz = 0;
      while (maxz < 138 && i + maxz < len && comb[i + maxz] == 0) maxz++;
      if (maxz >= 3) {
        int lim17 = maxz < 10 ? maxz : 10;
        int c17 = c0 + cost_sym[17] + 3;
        for (int r = 3; r <= lim17; r++) {
          if (c17 < dp[i + r]) {
            dp[i + r] = c17;
            prev_sym[i + r] = 17;
            prev_step[i + r] = (uint8_t)r;
          }
        }
        if (maxz >= 11) {
          int c18 = c0 + cost_sym[18] + 7;
          for (int r = 11; r <= maxz; r++) {
            if (c18 < dp[i + r]) {
              dp[i + r] = c18;
              prev_sym[i + r] = 18;
              prev_step[i + r] = (uint8_t)r;
            }
          }
        }
      }
    }
  }

  uint8_t rev_sym[320], rev_ex[320];
  int cnt = 0, cur = len;
  while (cur > 0) {
    uint8_t s = prev_sym[cur];
    uint8_t step = prev_step[cur];
    rev_sym[cnt] = s;
    if (s == 16) rev_ex[cnt] = (uint8_t)(step - 3);
    else if (s == 17) rev_ex[cnt] = (uint8_t)(step - 3);
    else if (s == 18) rev_ex[cnt] = (uint8_t)(step - 11);
    else rev_ex[cnt] = 0;
    cnt++;
    cur -= step;
  }
  memset(out_freq, 0, 19 * sizeof(int32_t));
  for (int i = 0; i < cnt; i++) {
    uint8_t s = rev_sym[cnt - 1 - i];
    out_rle[i] = s;
    out_extra[i] = rev_ex[cnt - 1 - i];
    out_freq[s]++;
  }
  return cnt;
}

static void calc_dyn_header(const uint8_t *ll_lens, const uint8_t *d_lens,
                            int full_dp, int save_best, DynHeader *out) {
  int hlit = 286;
  while (hlit > 257 && ll_lens[hlit - 1] == 0) hlit--;
  int hdist = 30;
  while (hdist > 1 && d_lens[hdist - 1] == 0) hdist--;
  int comb_len = hlit + hdist;

  uint8_t comb[320];
  memcpy(comb, ll_lens, (size_t)hlit);
  memcpy(comb + hlit, d_lens, (size_t)hdist);

  uint8_t tmp_rle[320], tmp_ex[320], tmp_cl[19], seed_cl[19];
  int32_t tmp_freq[19];

  int best_bits = INT_MAX, best_hclen = 4, best_rle_len = 0;
  for (int mode = 0; mode < 4; mode++) {
    int rle_len = encode_rle_greedy(comb, comb_len, (mode & 1) != 0, (mode & 2) != 0,
                                    tmp_rle, tmp_ex, tmp_freq);
    int hclen = 4;
    int bits = eval_cl_bits(tmp_freq, tmp_cl, &hclen);
    if (bits < best_bits) {
      best_bits = bits;
      best_hclen = hclen;
      best_rle_len = rle_len;
      memcpy(seed_cl, tmp_cl, 19);
      if (save_best) {
        memcpy(out->cl_lens, tmp_cl, 19);
        memcpy(out->rle_sym, tmp_rle, (size_t)rle_len);
        memcpy(out->rle_extra, tmp_ex, (size_t)rle_len);
      }
    }
  }

  if (full_dp) {
    for (int pass = 0; pass < 2; pass++) {
      int rle_len = encode_rle_dp(comb, comb_len, seed_cl, tmp_rle, tmp_ex, tmp_freq);
      int hclen = 4;
      int bits = eval_cl_bits(tmp_freq, tmp_cl, &hclen);
      memcpy(seed_cl, tmp_cl, 19);
      if (bits < best_bits) {
        best_bits = bits;
        best_hclen = hclen;
        best_rle_len = rle_len;
        if (save_best) {
          memcpy(out->cl_lens, tmp_cl, 19);
          memcpy(out->rle_sym, tmp_rle, (size_t)rle_len);
          memcpy(out->rle_extra, tmp_ex, (size_t)rle_len);
        }
      } else {
        break;
      }
    }
  }

  out->bits = best_bits;
  out->hlit = hlit;
  out->hdist = hdist;
  out->hclen = best_hclen;
  out->rle_len = best_rle_len;
}

static void optimize_counts_for_rle(const int32_t *counts, int length,
                                    int32_t *out_counts, int rel_shift) {
  memcpy(out_counts, counts, (size_t)length * sizeof(int32_t));
  int len = length;
  while (len > 0 && out_counts[len - 1] == 0) len--;
  if (len == 0) return;

  uint8_t good[288];
  memset(good, 0, (size_t)len);
  int32_t symbol = out_counts[0];
  int stride = 0;
  for (int i = 0; i <= len; i++) {
    if (i == len || out_counts[i] != symbol) {
      if ((symbol == 0 && stride >= 5) || (symbol != 0 && stride >= 7)) {
        for (int k = 0; k < stride; k++) good[i - k - 1] = 1;
      }
      stride = 1;
      if (i != len) symbol = out_counts[i];
    } else {
      stride++;
    }
  }

  stride = 0;
  int32_t limit = out_counts[0];
  int64_t sum = 0;
  for (int i = 0; i <= len; i++) {
    int32_t tol = rel_shift > 0 ? ((limit >> rel_shift) > 4 ? (limit >> rel_shift) : 4) : 4;
    int32_t diff = (i < len) ? (out_counts[i] > limit ? out_counts[i] - limit : limit - out_counts[i]) : tol;
    if (i == len || good[i] || diff >= tol) {
      if (stride >= 4 || (stride >= 3 && sum == 0)) {
        int32_t count = (int32_t)((sum + (stride >> 1)) / stride);
        if (count < 1) count = 1;
        if (sum == 0) count = 0;
        for (int k = 0; k < stride; k++) out_counts[i - k - 1] = count;
      }
      stride = 0;
      sum = 0;
      if (i < len - 3) {
        limit = (int32_t)(((int64_t)out_counts[i] + out_counts[i + 1] + out_counts[i + 2] + out_counts[i + 3] + 2) / 4);
      } else if (i < len) {
        limit = out_counts[i];
      } else {
        limit = 0;
      }
    }
    stride++;
    if (i != len) {
      sum += out_counts[i];
      if (stride >= 4) limit = (int32_t)((sum + (stride >> 1)) / stride);
    }
  }
}

static int64_t calc_block_dyn_bits(const int32_t *ll_freq, const int32_t *d_freq, int64_t extra_bits,
                                   uint8_t *out_ll_lens, uint8_t *out_d_lens, int try_rle_opt) {
  uint8_t ll_cands[5][286];
  int64_t ll_data[5];
  int n_ll = 1;

  uint8_t d_cands[3][30];
  int64_t d_data[3];
  int n_d = 1;

  build_huffman(ll_freq, 286, 15, ll_cands[0]);
  build_huffman(d_freq, 30, 15, d_cands[0]);
  int64_t b_ll0 = 0, b_d0 = 0;
  for (int i = 0; i < 286; i++) if (ll_freq[i] > 0) b_ll0 += (int64_t)ll_freq[i] * ll_cands[0][i];
  for (int i = 0; i < 30; i++) if (d_freq[i] > 0) b_d0 += (int64_t)d_freq[i] * d_cands[0][i];
  ll_data[0] = b_ll0;
  d_data[0] = b_d0;

  DynHeader hdr;
  if (!try_rle_opt) {
    calc_dyn_header(ll_cands[0], d_cands[0], 0, 0, &hdr);
    if (out_ll_lens) memcpy(out_ll_lens, ll_cands[0], 286);
    if (out_d_lens) memcpy(out_d_lens, d_cands[0], 30);
    return 3 + hdr.bits + extra_bits + b_ll0 + b_d0;
  }

  int32_t opt_ll[286], opt_d[30];
  const int ll_shifts[4] = { 0, 4, 3, 2 };
  for (int s = 0; s < 4; s++) {
    optimize_counts_for_rle(ll_freq, 286, opt_ll, ll_shifts[s]);
    uint8_t tmp[286];
    build_huffman(opt_ll, 286, 15, tmp);
    int ok = 1;
    int64_t db = 0;
    for (int i = 0; i < 286; i++) {
      if (ll_freq[i] > 0) {
        if (tmp[i] == 0) { ok = 0; break; }
        db += (int64_t)ll_freq[i] * tmp[i];
      }
    }
    if (!ok) continue;
    int dup = 0;
    for (int k = 0; k < n_ll; k++) {
      if (memcmp(ll_cands[k], tmp, 286) == 0) { dup = 1; break; }
    }
    if (!dup) {
      memcpy(ll_cands[n_ll], tmp, 286);
      ll_data[n_ll] = db;
      n_ll++;
    }
  }

  const int d_shifts[2] = { 0, 2 };
  for (int s = 0; s < 2; s++) {
    optimize_counts_for_rle(d_freq, 30, opt_d, d_shifts[s]);
    uint8_t tmp[30];
    build_huffman(opt_d, 30, 15, tmp);
    int ok = 1;
    int64_t db = 0;
    for (int i = 0; i < 30; i++) {
      if (d_freq[i] > 0) {
        if (tmp[i] == 0) { ok = 0; break; }
        db += (int64_t)d_freq[i] * tmp[i];
      }
    }
    if (!ok) continue;
    int dup = 0;
    for (int k = 0; k < n_d; k++) {
      if (memcmp(d_cands[k], tmp, 30) == 0) { dup = 1; break; }
    }
    if (!dup) {
      memcpy(d_cands[n_d], tmp, 30);
      d_data[n_d] = db;
      n_d++;
    }
  }

  int64_t best_total = BITS_INF;
  int best_li = 0, best_di = 0;
  for (int li = 0; li < n_ll; li++) {
    for (int di = 0; di < n_d; di++) {
      calc_dyn_header(ll_cands[li], d_cands[di], 1, 0, &hdr);
      int64_t tot = 3 + (int64_t)hdr.bits + extra_bits + ll_data[li] + d_data[di];
      if (tot < best_total) {
        best_total = tot;
        best_li = li;
        best_di = di;
      }
    }
  }
  if (out_ll_lens) memcpy(out_ll_lens, ll_cands[best_li], 286);
  if (out_d_lens) memcpy(out_d_lens, d_cands[best_di], 30);
  return best_total;
}

static int64_t calc_block_fixed_bits(const int32_t *ll_freq, const int32_t *d_freq, int64_t extra_bits) {
  int64_t bits = 3 + extra_bits;
  for (int i = 0; i < 286; i++) if (ll_freq[i] > 0) bits += (int64_t)ll_freq[i] * FIXED_LL_LENS[i];
  for (int i = 0; i < 30; i++) if (d_freq[i] > 0) bits += (int64_t)d_freq[i] * 5;
  return bits;
}

static int64_t eval_hist_bits(int32_t *ll_freq, const int32_t *d_freq, int64_t extra_bits) {
  ll_freq[256] = 1;
  int64_t dyn = calc_block_dyn_bits(ll_freq, d_freq, extra_bits, NULL, NULL, 0);
  int64_t fix = calc_block_fixed_bits(ll_freq, d_freq, extra_bits);
  return dyn < fix ? dyn : fix;
}

// ---------------------------------------------------------------- hashing & fast match compare

static inline uint32_t hash3(uint8_t b0, uint8_t b1, uint8_t b2) {
  uint32_t v = ((uint32_t)b0 << 10) ^ ((uint32_t)b1 << 5) ^ (uint32_t)b2;
  return ((v * 0x9e3779b1U) >> (32 - H3_BITS)) & H3_MASK;
}

static inline uint32_t hash4_ptr(const uint8_t *p) {
  uint32_t v;
  memcpy(&v, p, 4);
  return ((v * 0x1e35a7bdU) >> (32 - H4_BITS)) & H4_MASK;
}

static inline uint32_t hash6_ptr(const uint8_t *p) {
  uint32_t v1;
  uint16_t v2;
  memcpy(&v1, p, 4);
  memcpy(&v2, p + 4, 2);
  uint32_t h = (v1 ^ ((uint32_t)v2 * 0x9e3779b1U)) * 0x1e35a7bdU;
  return (h >> (32 - H6_BITS)) & H6_MASK;
}

static inline uint32_t hashB_vals(int sb_key, uint8_t b0, uint8_t b1, uint8_t b2, uint8_t b3) {
  return (uint32_t)(((sb_key << 8) ^ ((b0 * 31 + b1 * 17 + b2 * 7 + b3) & 0xff)) & 0xffff);
}

static inline int match_len_fast(const uint8_t *a, const uint8_t *b, int l, int max_len) {
  while (l + 8 <= max_len) {
    uint64_t va, vb;
    memcpy(&va, a + l, 8);
    memcpy(&vb, b + l, 8);
    uint64_t diff = va ^ vb;
    if (diff) return l + (__builtin_ctzll(diff) >> 3);
    l += 8;
  }
  while (l < max_len && a[l] == b[l]) l++;
  return l;
}

// ---------------------------------------------------------------- PNG seed splits

typedef struct {
  int *pos;
  int len;
  int cap;
} IntVec;

static int iv_push(IntVec *v, int x) {
  if (v->len >= v->cap) {
    int nc = v->cap ? v->cap * 2 : 64;
    int *np = (int *)realloc(v->pos, (size_t)nc * sizeof(int));
    if (!np) return ERR_OOM;
    v->pos = np;
    v->cap = nc;
  }
  v->pos[v->len++] = x;
  return OK;
}

static void sort_ints(int *a, int n) {
  for (int i = 1; i < n; i++) {
    int v = a[i], j = i - 1;
    while (j >= 0 && a[j] > v) {
      a[j + 1] = a[j];
      j--;
    }
    a[j + 1] = v;
  }
}

static int extract_png_seed_splits(const uint8_t *raw, int raw_len, int row_bytes, int bpp,
                                   const int *extra_seeds, int n_extra, IntVec *out) {
  out->pos = NULL;
  out->len = 0;
  out->cap = 0;
  IntVec all = { NULL, 0, 0 };

  if (row_bytes > 1 && raw_len >= row_bytes * 16 && (raw_len % row_bytes) == 0) {
    int height = raw_len / row_bytes;
    int stride = row_bytes - 1;
    uint8_t *fs = (uint8_t *)malloc((size_t)height);
    if (!fs) return ERR_OOM;
    int valid_filters = 1;
    for (int y = 0; y < height; y++) {
      uint8_t f = raw[(size_t)y * (size_t)row_bytes];
      if (f > 4) valid_filters = 0;
      fs[y] = f;
    }
    if (valid_filters) {
      for (int y = 1; y < height - 1; y++) {
        if (fs[y - 1] == fs[y + 1] && fs[y] != fs[y - 1]) fs[y] = fs[y - 1];
      }
      int *b_y0 = (int *)malloc((size_t)height * sizeof(int));
      int *b_y1 = (int *)malloc((size_t)height * sizeof(int));
      if (!b_y0 || !b_y1) {
        free(fs); free(b_y0); free(b_y1); free(all.pos);
        return ERR_OOM;
      }
      int nb = 0, y = 0;
      while (y < height) {
        uint8_t f = fs[y];
        int y1 = y + 1;
        while (y1 < height && fs[y1] == f) y1++;
        b_y0[nb] = y;
        b_y1[nb] = y1;
        nb++;
        y = y1;
      }
      int min_band = (bpp == 1) ? 10 : 8;
      for (int i = 1; i < nb; i++) {
        int l0 = b_y1[i - 1] - b_y0[i - 1];
        int l1 = b_y1[i] - b_y0[i];
        int keep = (nb <= 36) ? (l1 >= min_band || l0 >= min_band) : (l1 >= min_band && l0 >= min_band);
        if (keep && iv_push(&all, b_y0[i] * row_bytes) != OK) {
          free(fs); free(b_y0); free(b_y1); free(all.pos);
          return ERR_OOM;
        }
      }
      free(b_y0);
      free(b_y1);
    }
    free(fs);

    if (height >= 24 && height <= 16384) {
      int32_t *pref = (int32_t *)malloc((size_t)(height + 1) * 16 * sizeof(int32_t));
      double *D = (double *)calloc((size_t)height, sizeof(double));
      if (!pref || !D) {
        free(pref); free(D); free(all.pos);
        return ERR_OOM;
      }
      memset(pref, 0, 16 * sizeof(int32_t));
      for (int y = 0; y < height; y++) {
        int32_t *prev_row = pref + (size_t)y * 16;
        int32_t *cur_row = pref + (size_t)(y + 1) * 16;
        memcpy(cur_row, prev_row, 16 * sizeof(int32_t));
        const uint8_t *rp = raw + (size_t)y * (size_t)row_bytes + 1;
        for (int i = 0; i < stride; i++) cur_row[RES_BIN16[rp[i]]]++;
      }
      const int win = 8;
      double inv_norm = 1.0 / ((double)win * (double)stride);
      double sumD = 0.0, sumD2 = 0.0;
      int cntD = 0;
      for (int y = win; y <= height - win; y++) {
        const int32_t *pA = pref + (size_t)(y - win) * 16;
        const int32_t *pM = pref + (size_t)y * 16;
        const int32_t *pB = pref + (size_t)(y + win) * 16;
        int32_t l1 = 0;
        for (int b = 0; b < 16; b++) {
          int32_t left = pM[b] - pA[b];
          int32_t right = pB[b] - pM[b];
          int32_t diff = left - right;
          l1 += diff < 0 ? -diff : diff;
        }
        double val = (double)l1 * inv_norm;
        D[y] = val;
        sumD += val;
        sumD2 += val * val;
        cntD++;
      }
      if (cntD > 0) {
        double meanD = sumD / (double)cntD;
        double varD = sumD2 / (double)cntD - meanD * meanD;
        if (varD < 0.0) varD = 0.0;
        double thresh = meanD + 1.5 * fast_sqrt(varD);
        if (thresh < 0.04) thresh = 0.04;
        typedef struct { int y; double v; } Peak;
        Peak *peaks = (Peak *)malloc((size_t)height * sizeof(Peak));
        int np = 0;
        if (peaks) {
          for (int y = win; y <= height - win; y++) {
            double v = D[y];
            if (v <= thresh) continue;
            int is_peak = 1;
            int lo = y - 12 > win ? y - 12 : win;
            int hi = y + 12 < height - win ? y + 12 : height - win;
            for (int k = lo; k <= hi; k++) {
              if (k != y && (D[k] > v || (D[k] == v && k < y))) {
                is_peak = 0;
                break;
              }
            }
            if (is_peak) {
              peaks[np].y = y;
              peaks[np].v = v;
              np++;
            }
          }
          for (int i = 1; i < np; i++) {
            Peak pk = peaks[i];
            int j = i - 1;
            while (j >= 0 && (peaks[j].v < pk.v || (peaks[j].v == pk.v && peaks[j].y > pk.y))) {
              peaks[j + 1] = peaks[j];
              j--;
            }
            peaks[j + 1] = pk;
          }
          int lim = np < 16 ? np : 16;
          for (int i = 0; i < lim; i++) {
            if (iv_push(&all, peaks[i].y * row_bytes) != OK) {
              free(peaks); free(pref); free(D); free(all.pos);
              return ERR_OOM;
            }
          }
          free(peaks);
        }
      }
      free(pref);
      free(D);
    }
  }

  for (int i = 0; i < n_extra; i++) {
    if (iv_push(&all, extra_seeds[i]) != OK) {
      free(all.pos);
      return ERR_OOM;
    }
  }
  if (all.len == 0) {
    free(all.pos);
    return OK;
  }

  sort_ints(all.pos, all.len);
  int min_gap = (row_bytes > 1) ? 6 * row_bytes : 256;
  int max_pos = raw_len - min_gap;
  for (int i = 0; i < all.len; i++) {
    int p = all.pos[i];
    if (p < min_gap || p > max_pos) continue;
    if (out->len == 0 || p - out->pos[out->len - 1] >= min_gap) {
      if (iv_push(out, p) != OK) {
        free(all.pos);
        free(out->pos);
        out->pos = NULL;
        out->len = 0;
        return ERR_OOM;
      }
    }
  }
  free(all.pos);
  return OK;
}

// ---------------------------------------------------------------- Fast Lazy LZ77 for block splitting

typedef struct {
  uint16_t *lit_len;
  uint16_t *dist;
  int32_t *pos;
  int num_syms;
  int cap;
} LazyLZ77;

static void free_lazy(LazyLZ77 *lz) {
  free(lz->lit_len);
  free(lz->dist);
  free(lz->pos);
  memset(lz, 0, sizeof(*lz));
}

static int lazy_grow(LazyLZ77 *lz, int max_n) {
  int nc = lz->cap + (lz->cap >> 1);
  if (nc < lz->cap + 65536) nc = lz->cap + 65536;
  if (nc > max_n + 64) nc = max_n + 64;
  uint16_t *nl = (uint16_t *)realloc(lz->lit_len, (size_t)nc * sizeof(uint16_t));
  if (!nl) return ERR_OOM;
  lz->lit_len = nl;
  uint16_t *nd = (uint16_t *)realloc(lz->dist, (size_t)nc * sizeof(uint16_t));
  if (!nd) return ERR_OOM;
  lz->dist = nd;
  int32_t *np = (int32_t *)realloc(lz->pos, (size_t)nc * sizeof(int32_t));
  if (!np) return ERR_OOM;
  lz->pos = np;
  lz->cap = nc;
  return OK;
}

static inline void lazy_find_best(const uint8_t *data, int n, int pos, int bpp, int row_bytes,
                                  int max_chain, const int32_t *head, const int32_t *prev,
                                  int *out_len, int *out_dist) {
  int max_len = n - pos < 258 ? n - pos : 258;
  if (max_len < 3) {
    *out_len = 0;
    *out_dist = 0;
    return;
  }
  uint8_t b0 = data[pos], b1 = data[pos + 1], b2 = data[pos + 2];
  int bl = 2, bd = 0;

  if (pos >= 1 && data[pos - 1] == b0 && data[pos] == b1 && data[pos + 1] == b2) {
    int l = match_len_fast(data + pos - 1, data + pos, 3, max_len);
    bl = l;
    bd = 1;
    if (bl == max_len) { *out_len = bl; *out_dist = bd; return; }
  }
  if (bpp > 1 && pos >= bpp && data[pos - bpp] == b0 && data[pos - bpp + 1] == b1 && data[pos - bpp + 2] == b2) {
    int l = match_len_fast(data + pos - bpp, data + pos, 3, max_len);
    if (l > bl) {
      bl = l;
      bd = bpp;
      if (bl == max_len) { *out_len = bl; *out_dist = bd; return; }
    }
  }
  if (row_bytes > bpp && row_bytes <= WIN_SIZE && pos >= row_bytes &&
      data[pos - row_bytes] == b0 && data[pos - row_bytes + 1] == b1 && data[pos - row_bytes + 2] == b2) {
    int l = match_len_fast(data + pos - row_bytes, data + pos, 3, max_len);
    if (l > bl) {
      bl = l;
      bd = row_bytes;
      if (bl == max_len) { *out_len = bl; *out_dist = bd; return; }
    }
  }

  int min_pos = pos > WIN_SIZE ? pos - WIN_SIZE : 0;
  uint32_t h = hash3(b0, b1, b2);
  int p = head[h];
  int chain = max_chain;
  uint8_t scan_end = data[pos + bl];
  uint8_t scan_end_m1 = data[pos + bl - 1];
  while (p >= min_pos && chain-- > 0) {
    if (data[p + bl] == scan_end && data[p + bl - 1] == scan_end_m1 &&
        data[p] == b0 && data[p + 1] == b1 && data[p + 2] == b2) {
      int l = match_len_fast(data + p, data + pos, 3, max_len);
      if (l > bl) {
        bl = l;
        bd = pos - p;
        if (bl == max_len) break;
        scan_end = data[pos + bl];
        scan_end_m1 = data[pos + bl - 1];
      }
    }
    int next = prev[p & WIN_MASK];
    if (next >= p) break;
    p = next;
  }
  if (bl >= 3) {
    *out_len = bl;
    *out_dist = bd;
  } else {
    *out_len = 0;
    *out_dist = 0;
  }
}

static int run_fast_lazy_lz77(const uint8_t *data, int n, int bpp, int row_bytes,
                              int max_chain, LazyLZ77 *lz) {
  memset(lz, 0, sizeof(*lz));
  int32_t *head = (int32_t *)malloc(H3_SIZE * sizeof(int32_t));
  int32_t *prev = (int32_t *)malloc(WIN_SIZE * sizeof(int32_t));
  if (!head || !prev) {
    free(head); free(prev);
    return ERR_OOM;
  }
  memset(head, 0xff, H3_SIZE * sizeof(int32_t));
  memset(prev, 0xff, WIN_SIZE * sizeof(int32_t));

  int cap = n >> 2;
  if (cap < 4096) cap = 4096;
  lz->lit_len = (uint16_t *)malloc((size_t)cap * sizeof(uint16_t));
  lz->dist = (uint16_t *)malloc((size_t)cap * sizeof(uint16_t));
  lz->pos = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
  if (!lz->lit_len || !lz->dist || !lz->pos) {
    free(head); free(prev); free_lazy(lz);
    return ERR_OOM;
  }
  lz->cap = cap;
  lz->num_syms = 0;

  int pos = 0;
  while (pos < n) {
    if (lz->num_syms >= lz->cap) {
      if (lazy_grow(lz, n) != OK) {
        free(head); free(prev); free_lazy(lz);
        return ERR_OOM;
      }
    }
    if (pos + 2 < n) {
      int len1 = 0, dist1 = 0;
      lazy_find_best(data, n, pos, bpp, row_bytes, max_chain, head, prev, &len1, &dist1);
      uint32_t h0 = hash3(data[pos], data[pos + 1], data[pos + 2]);
      prev[pos & WIN_MASK] = head[h0];
      head[h0] = pos;
      if (len1 >= 3) {
        if (len1 < 96 && pos + 3 < n) {
          int len2 = 0, dist2 = 0;
          lazy_find_best(data, n, pos + 1, bpp, row_bytes, max_chain, head, prev, &len2, &dist2);
          if (len2 > len1 + 1) {
            lz->lit_len[lz->num_syms] = data[pos];
            lz->dist[lz->num_syms] = 0;
            lz->pos[lz->num_syms] = pos;
            lz->num_syms++;
            pos++;
            continue;
          }
        }
        lz->lit_len[lz->num_syms] = (uint16_t)(256 + len1);
        lz->dist[lz->num_syms] = (uint16_t)dist1;
        lz->pos[lz->num_syms] = pos;
        lz->num_syms++;
        int end_ins = pos + len1 < n - 2 ? pos + len1 : n - 2;
        int k_start = (dist1 <= bpp && len1 >= 64 && end_ins - 4 > pos + 1) ? end_ins - 4 : pos + 1;
        for (int k = k_start; k < end_ins; k++) {
          uint32_t hk = hash3(data[k], data[k + 1], data[k + 2]);
          prev[k & WIN_MASK] = head[hk];
          head[hk] = k;
        }
        pos += len1;
        continue;
      }
    }
    lz->lit_len[lz->num_syms] = data[pos];
    lz->dist[lz->num_syms] = 0;
    lz->pos[lz->num_syms] = pos;
    lz->num_syms++;
    pos++;
  }

  free(head);
  free(prev);
  return OK;
}

// ---------------------------------------------------------------- Block splitting (Greedy + Exact 1D DP Partition)

static int64_t estimate_lz77_range_bits(const uint16_t *sym_ll, const uint16_t *sym_d, int l, int r) {
  int32_t ll[286], d[30];
  memset(ll, 0, sizeof(ll));
  memset(d, 0, sizeof(d));
  int64_t extra = 0;
  for (int i = l; i < r; i++) {
    uint16_t v = sym_ll[i];
    if (v < 256) {
      ll[v]++;
    } else {
      int len = v - 256;
      int dist = sym_d[i];
      ll[LEN_TO_SYM[len]]++;
      d[DIST_TO_SYM[dist]]++;
      extra += LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
    }
  }
  return eval_hist_bits(ll, d, extra);
}

typedef struct {
  int pos;
  int64_t cost;
  int64_t whole_cost;
} SplitRes;

static SplitRes find_best_split_point(const uint16_t *sym_ll, const uint16_t *sym_d,
                                      const int32_t *sym_pos, int row_bytes,
                                      int l, int r, const int *cand_seeds, int n_seeds) {
  int32_t base_ll[286], base_d[30];
  memset(base_ll, 0, sizeof(base_ll));
  memset(base_d, 0, sizeof(base_d));
  int64_t total_extra = 0;
  for (int i = l; i < r; i++) {
    uint16_t v = sym_ll[i];
    if (v < 256) {
      base_ll[v]++;
    } else {
      int len = v - 256, dist = sym_d[i];
      base_ll[LEN_TO_SYM[len]]++;
      base_d[DIST_TO_SYM[dist]]++;
      total_extra += LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
    }
  }
  int64_t whole_cost = eval_hist_bits(base_ll, base_d, total_extra);
  base_ll[256] = 0;

  int32_t lo_ll[286], lo_d[30], left_ll[286], left_d[30], right_ll[286], right_d[30];
  memset(lo_ll, 0, sizeof(lo_ll));
  memset(lo_d, 0, sizeof(lo_d));
  int64_t lo_extra = 0;
  int lo = l, hi = r;
  int best_pos = l;
  int64_t best_cost = BITS_INF;
  const int NUM = 15;
  int pts[15];

  while (hi - lo > NUM) {
    memcpy(left_ll, lo_ll, sizeof(left_ll));
    memcpy(left_d, lo_d, sizeof(left_d));
    int64_t left_extra = lo_extra;
    for (int s = 0; s < 286; s++) right_ll[s] = base_ll[s] - lo_ll[s];
    for (int s = 0; s < 30; s++) right_d[s] = base_d[s] - lo_d[s];
    int64_t right_extra = total_extra - lo_extra;

    int cursor = lo;
    int min_idx = 0;
    int64_t min_val = BITS_INF;
    for (int i = 0; i < NUM; i++) {
      int p = lo + (int)(((int64_t)(i + 1) * (hi - lo)) / (NUM + 1));
      pts[i] = p;
      while (cursor < p) {
        uint16_t v = sym_ll[cursor];
        if (v < 256) {
          left_ll[v]++;
          right_ll[v]--;
        } else {
          int len = v - 256, dist = sym_d[cursor];
          uint16_t ls = LEN_TO_SYM[len];
          uint8_t ds = DIST_TO_SYM[dist];
          int eb = LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
          left_ll[ls]++; right_ll[ls]--;
          left_d[ds]++; right_d[ds]--;
          left_extra += eb; right_extra -= eb;
        }
        cursor++;
      }
      int64_t c = eval_hist_bits(left_ll, left_d, left_extra) +
                  eval_hist_bits(right_ll, right_d, right_extra);
      left_ll[256] = 0;
      right_ll[256] = 0;
      if (c < min_val) { min_val = c; min_idx = i; }
      if (c < best_cost) { best_cost = c; best_pos = p; }
    }
    int new_lo = (min_idx == 0) ? lo : pts[min_idx - 1];
    int new_hi = (min_idx == NUM - 1) ? hi : pts[min_idx + 1];
    for (int k = lo; k < new_lo; k++) {
      uint16_t v = sym_ll[k];
      if (v < 256) {
        lo_ll[v]++;
      } else {
        int len = v - 256, dist = sym_d[k];
        lo_ll[LEN_TO_SYM[len]]++;
        lo_d[DIST_TO_SYM[dist]]++;
        lo_extra += LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
      }
    }
    lo = new_lo;
    hi = new_hi;
  }

  if (cand_seeds && n_seeds > 0) {
    for (int si = 0; si < n_seeds; si++) {
      int p = cand_seeds[si];
      if (p <= l + 40 || p >= r - 40) continue;
      int64_t c = estimate_lz77_range_bits(sym_ll, sym_d, l, p) +
                  estimate_lz77_range_bits(sym_ll, sym_d, p, r);
      if (c < best_cost) {
        best_cost = c;
        best_pos = p;
      }
    }
  }

  // Snap to nearby run / row boundaries within +-24 symbols around best_pos
  if (best_pos > l + 40 && best_pos < r - 40) {
    int snap_cands[6];
    int n_snap = 0;
    int s_lo = best_pos - 24 > l + 40 ? best_pos - 24 : l + 40;
    int s_hi = best_pos + 24 < r - 40 ? best_pos + 24 : r - 40;
    for (int p = s_lo; p <= s_hi && n_snap < 4; p++) {
      int prev_long = (sym_ll[p - 1] >= 256 + 16);
      int cur_long = (sym_ll[p] >= 256 + 16);
      if (prev_long != cur_long && p != best_pos) snap_cands[n_snap++] = p;
    }
    if (sym_pos && row_bytes > 1) {
      int cur_row = sym_pos[best_pos] / row_bytes;
      for (int dr = 0; dr <= 1 && n_snap < 6; dr++) {
        int target_byte = (cur_row + dr) * row_bytes;
        int p = best_pos;
        while (p > s_lo && sym_pos[p] > target_byte) p--;
        while (p < s_hi && sym_pos[p] < target_byte) p++;
        if (p > l + 40 && p < r - 40 && p != best_pos) snap_cands[n_snap++] = p;
      }
    }
    for (int si = 0; si < n_snap; si++) {
      int p = snap_cands[si];
      int64_t c = estimate_lz77_range_bits(sym_ll, sym_d, l, p) +
                  estimate_lz77_range_bits(sym_ll, sym_d, p, r);
      if (c < best_cost) {
        best_cost = c;
        best_pos = p;
      }
    }
  }

  SplitRes res = { best_pos, best_cost, whole_cost };
  return res;
}

typedef struct {
  int pos[256];
  int count;
} SplitList;

static void split_lz77_blocks(const uint16_t *sym_ll, const uint16_t *sym_d,
                              const int32_t *sym_pos, int row_bytes,
                              int num_syms, int max_blocks,
                              const int *init_splits, int init_count,
                              const int *cand_seeds, int n_seeds,
                              SplitList *out) {
  if (max_blocks > 128) max_blocks = 128;
  if (num_syms < 160) {
    out->pos[0] = 0;
    out->pos[1] = num_syms;
    out->count = 2;
    return;
  }
  if (init_splits && init_count >= 2 && init_count <= 250) {
    memcpy(out->pos, init_splits, (size_t)init_count * sizeof(int));
    out->count = init_count;
  } else {
    out->pos[0] = 0;
    out->pos[1] = num_syms;
    out->count = 2;
  }

  int cached[256];
  int cache_pos[256];
  int64_t cache_gain[256];
  memset(cached, 0, sizeof(cached));

  while (out->count - 1 < max_blocks) {
    int best_idx = -1;
    int64_t best_gain = -1;
    for (int i = 0; i < out->count - 1; i++) {
      int l = out->pos[i], r = out->pos[i + 1];
      if (r - l < 160) continue;
      if (!cached[i]) {
        SplitRes sr = find_best_split_point(sym_ll, sym_d, sym_pos, row_bytes, l, r, cand_seeds, n_seeds);
        cached[i] = 1;
        cache_pos[i] = sr.pos;
        if (sr.cost < sr.whole_cost - 20 && sr.pos > l + 40 && sr.pos < r - 40) {
          cache_gain[i] = sr.whole_cost - sr.cost;
        } else {
          cache_gain[i] = -1;
        }
      }
      if (cache_gain[i] > best_gain) {
        best_gain = cache_gain[i];
        best_idx = i;
      }
    }
    if (best_idx == -1) break;
    int split_p = cache_pos[best_idx];
    for (int j = out->count; j > best_idx + 1; j--) out->pos[j] = out->pos[j - 1];
    for (int j = out->count - 1; j > best_idx + 1; j--) {
      cached[j] = cached[j - 1];
      cache_pos[j] = cache_pos[j - 1];
      cache_gain[j] = cache_gain[j - 1];
    }
    out->pos[best_idx + 1] = split_p;
    out->count++;
    cached[best_idx] = 0;
    cached[best_idx + 1] = 0;
  }
}

// Exact 1D Optimal Partition DP on M <= 24 equal slices over [l, r).
// Globally optimal over all multi-cut combinations (escapes greedy 1-cut & 2-cut traps on
// alternating multi-band [A|B|A|B|...] galleries and tiled screenshots in < 1 ms).
// Returns number of boundaries written to out_pos (including l and r), or 0 if no improving split.
static int find_optimal_dp_partition(const uint16_t *sym_ll, const uint16_t *sym_d,
                                     int l, int r, int max_parts, int out_pos[32]) {
  int len = r - l;
  if (len < 600 || max_parts < 2) return 0;
  int M = len / 120;
  if (M > 24) M = 24;
  if (M < 4) return 0;
  if (max_parts > M) max_parts = M;
  if (max_parts > 16) max_parts = 16;

  int pts[25];
  for (int i = 0; i <= M; i++) pts[i] = l + (int)(((int64_t)i * len) / M);

  int32_t pref_ll[25][286];
  int32_t pref_d[25][30];
  int64_t pref_ex[25];
  memset(pref_ll[0], 0, sizeof(pref_ll[0]));
  memset(pref_d[0], 0, sizeof(pref_d[0]));
  pref_ex[0] = 0;

  for (int i = 0; i < M; i++) {
    memcpy(pref_ll[i + 1], pref_ll[i], sizeof(pref_ll[0]));
    memcpy(pref_d[i + 1], pref_d[i], sizeof(pref_d[0]));
    int64_t ex = pref_ex[i];
    for (int k = pts[i]; k < pts[i + 1]; k++) {
      uint16_t v = sym_ll[k];
      if (v < 256) {
        pref_ll[i + 1][v]++;
      } else {
        int ml = v - 256, md = sym_d[k];
        pref_ll[i + 1][LEN_TO_SYM[ml]]++;
        pref_d[i + 1][DIST_TO_SYM[md]]++;
        ex += LEN_TO_EXTRA[ml] + DIST_TO_EXTRA[md];
      }
    }
    pref_ex[i + 1] = ex;
  }

  int64_t cost[25][25];
  int32_t h_ll[286], h_d[30];
  for (int i = 0; i < M; i++) {
    for (int j = i + 1; j <= M; j++) {
      for (int s = 0; s < 286; s++) h_ll[s] = pref_ll[j][s] - pref_ll[i][s];
      for (int s = 0; s < 30; s++) h_d[s] = pref_d[j][s] - pref_d[i][s];
      cost[i][j] = eval_hist_bits(h_ll, h_d, pref_ex[j] - pref_ex[i]);
    }
  }

  int64_t dp[17][25];
  int prev_cut[17][25];
  for (int k = 0; k <= max_parts; k++) {
    for (int j = 0; j <= M; j++) {
      dp[k][j] = BITS_INF;
      prev_cut[k][j] = 0;
    }
  }
  dp[0][0] = 0;
  for (int j = 1; j <= M; j++) {
    dp[1][j] = cost[0][j];
    prev_cut[1][j] = 0;
  }
  for (int k = 2; k <= max_parts; k++) {
    for (int j = k; j <= M; j++) {
      int64_t best = BITS_INF;
      int best_i = k - 1;
      for (int i = k - 1; i < j; i++) {
        int64_t c = dp[k - 1][i] + cost[i][j];
        if (c < best) {
          best = c;
          best_i = i;
        }
      }
      dp[k][j] = best;
      prev_cut[k][j] = best_i;
    }
  }

  int64_t whole = cost[0][M];
  int best_k = 1;
  int64_t best_tot = whole;
  for (int k = 2; k <= max_parts; k++) {
    if (dp[k][M] < best_tot) {
      best_tot = dp[k][M];
      best_k = k;
    }
  }
  if (best_k < 2 || best_tot >= whole - 48) return 0;

  int tmp[32];
  int cur = M;
  tmp[best_k] = pts[M];
  for (int k = best_k; k >= 1; k--) {
    int p = prev_cut[k][cur];
    tmp[k - 1] = pts[p];
    cur = p;
  }
  for (int i = 0; i <= best_k; i++) out_pos[i] = tmp[i];

  // 1-pass local boundary refinement on each interior cut using exact 15-point search
  for (int i = 1; i < best_k; i++) {
    SplitRes sr = find_best_split_point(sym_ll, sym_d, NULL, 1, out_pos[i - 1], out_pos[i + 1], NULL, 0);
    if (sr.pos > out_pos[i - 1] + 40 && sr.pos < out_pos[i + 1] - 40) {
      int64_t cur_pair = estimate_lz77_range_bits(sym_ll, sym_d, out_pos[i - 1], out_pos[i]) +
                         estimate_lz77_range_bits(sym_ll, sym_d, out_pos[i], out_pos[i + 1]);
      if (sr.cost < cur_pair) out_pos[i] = sr.pos;
    }
  }
  return best_k + 1;
}

// ---------------------------------------------------------------- Multi-hash persistent match finder

typedef struct {
  int32_t head3[H3_SIZE];
  int32_t prev3[WIN_SIZE];
  int32_t head4[H4_SIZE];
  int32_t prev4[WIN_SIZE];
  int32_t head6[H6_SIZE];
  int32_t prev6[WIN_SIZE];
  int32_t head2[65536];
  int32_t prev2[WIN_SIZE];
  int32_t headB[65536];
  int32_t prevB[WIN_SIZE];
} HashState;

static void hash_state_reset(HashState *st) {
  memset(st->head3, 0xff, sizeof(st->head3));
  memset(st->prev3, 0xff, sizeof(st->prev3));
  memset(st->head4, 0xff, sizeof(st->head4));
  memset(st->prev4, 0xff, sizeof(st->prev4));
  memset(st->head6, 0xff, sizeof(st->head6));
  memset(st->prev6, 0xff, sizeof(st->prev6));
  memset(st->head2, 0xff, sizeof(st->head2));
  memset(st->prev2, 0xff, sizeof(st->prev2));
  memset(st->headB, 0xff, sizeof(st->headB));
  memset(st->prevB, 0xff, sizeof(st->prevB));
}

typedef struct {
  int32_t *match_off;     // B + 1
  uint32_t *matches;      // packed (dSym, len-3, dist-1)
  int m_cap;
  int m_count;
  uint16_t *run258;       // B (same-distance contiguous 258-byte runs)
  uint16_t *same;         // B
  uint16_t *same_bpp;     // B
  uint16_t *same_row;     // B
  int b_cap;
} MatchCache;

static void free_match_cache(MatchCache *mc) {
  free(mc->match_off);
  free(mc->matches);
  free(mc->run258);
  free(mc->same);
  free(mc->same_bpp);
  free(mc->same_row);
  memset(mc, 0, sizeof(*mc));
}

static int mc_ensure_block(MatchCache *mc, int B) {
  if (B > mc->b_cap) {
    int32_t *mo = (int32_t *)realloc(mc->match_off, (size_t)(B + 1) * sizeof(int32_t));
    if (!mo) return ERR_OOM;
    mc->match_off = mo;
    uint16_t *r258 = (uint16_t *)realloc(mc->run258, (size_t)B * sizeof(uint16_t));
    if (!r258) return ERR_OOM;
    mc->run258 = r258;
    uint16_t *sm = (uint16_t *)realloc(mc->same, (size_t)B * sizeof(uint16_t));
    if (!sm) return ERR_OOM;
    mc->same = sm;
    uint16_t *sb = (uint16_t *)realloc(mc->same_bpp, (size_t)B * sizeof(uint16_t));
    if (!sb) return ERR_OOM;
    mc->same_bpp = sb;
    uint16_t *sr = (uint16_t *)realloc(mc->same_row, (size_t)B * sizeof(uint16_t));
    if (!sr) return ERR_OOM;
    mc->same_row = sr;
    mc->b_cap = B;
  }
  int need_m = B * 3;
  if (need_m < 8192) need_m = 8192;
  if (mc->m_cap < need_m) {
    uint32_t *mb = (uint32_t *)realloc(mc->matches, (size_t)need_m * sizeof(uint32_t));
    if (!mb) return ERR_OOM;
    mc->matches = mb;
    mc->m_cap = need_m;
  }
  return OK;
}

static inline void record_ds(uint32_t *ds_mask, uint16_t ds_len[30], uint16_t ds_dist[30],
                             int l, int d) {
  uint32_t ds = DIST_TO_SYM[d];
  uint32_t bit = 1U << ds;
  if (!(*ds_mask & bit)) {
    *ds_mask |= bit;
    ds_len[ds] = (uint16_t)l;
    ds_dist[ds] = (uint16_t)d;
  } else if (l > (int)ds_len[ds]) {
    ds_len[ds] = (uint16_t)l;
    ds_dist[ds] = (uint16_t)d;
  }
}

static int build_block_match_cache(const uint8_t *data, int b_start, int b_end,
                                   int bpp, int row_bytes, int max_chain,
                                   HashState *st, MatchCache *mc) {
  int B = b_end - b_start;
  if (mc_ensure_block(mc, B) != OK) return ERR_OOM;

  uint16_t *same = mc->same;
  uint16_t *same_bpp = mc->same_bpp;
  uint16_t *same_row = mc->same_row;
  {
    int r = 0;
    for (int i = B - 1; i >= 0; i--) {
      int p = b_start + i;
      if (i + 1 < B && data[p] == data[p + 1]) r = r < 520 ? r + 1 : 520;
      else r = 1;
      same[i] = (uint16_t)r;
    }
  }
  int has_bpp = (bpp > 1);
  if (has_bpp) {
    int rb = 0;
    for (int i = B - 1; i >= 0; i--) {
      int p = b_start + i;
      if (p >= bpp && data[p] == data[p - bpp]) rb = rb < 520 ? rb + 1 : 520;
      else rb = 0;
      same_bpp[i] = (uint16_t)rb;
    }
  }
  int has_row = (row_bytes > bpp && row_bytes <= WIN_SIZE);
  if (has_row) {
    int rr = 0;
    for (int i = B - 1; i >= 0; i--) {
      int p = b_start + i;
      if (p >= row_bytes && data[p] == data[p - row_bytes]) rr = rr < 520 ? rr + 1 : 520;
      else rr = 0;
      same_row[i] = (uint16_t)rr;
    }
  }

  int32_t *match_off = mc->match_off;
  uint32_t *matches = mc->matches;
  int m_cap = mc->m_cap;
  int m_count = 0;

  int32_t *head3 = st->head3, *prev3 = st->prev3;
  int32_t *head4 = st->head4, *prev4 = st->prev4;
  int32_t *head6 = st->head6, *prev6 = st->prev6;
  int32_t *head2 = st->head2, *prev2 = st->prev2;
  int32_t *headB = st->headB, *prevB = st->prevB;

  uint16_t ds_len[30];
  uint16_t ds_dist[30];
  uint32_t loc_m[32];

  int close_strides[4];
  int n_close = 0;
  if (has_bpp) {
    close_strides[n_close++] = bpp * 2;
    if (bpp * 3 <= WIN_SIZE) close_strides[n_close++] = bpp * 3;
  }
  if (has_row) {
    if (row_bytes - bpp > bpp) close_strides[n_close++] = row_bytes - bpp;
    if (row_bytes + bpp <= WIN_SIZE) close_strides[n_close++] = row_bytes + bpp;
  }
  int far_strides[4];
  int n_far = 0;
  if (has_row) {
    if (row_bytes * 2 <= WIN_SIZE) far_strides[n_far++] = row_bytes * 2;
    if (row_bytes * 3 <= WIN_SIZE) far_strides[n_far++] = row_bytes * 3;
    if (row_bytes * 4 <= WIN_SIZE) far_strides[n_far++] = row_bytes * 4;
    if (row_bytes * 8 <= WIN_SIZE) far_strides[n_far++] = row_bytes * 8;
  }

  for (int i = 0; i < B; i++) {
    match_off[i] = m_count;
    int pos = b_start + i;
    int rem = b_end - pos;
    int s_here = same[i];
    if (rem < 3) continue;

    if (m_count + 32 > m_cap) {
      int nc = m_cap * 2;
      if (nc < m_count + 64) nc = m_count + 64;
      uint32_t *nb = (uint32_t *)realloc(matches, (size_t)nc * sizeof(uint32_t));
      if (!nb) return ERR_OOM;
      matches = mc->matches = nb;
      m_cap = mc->m_cap = nc;
    }

    // Fast path: 258-byte same-byte repeat at d=1
    if (pos > 0 && data[pos] == data[pos - 1] && s_here >= 258) {
      matches[m_count++] = PACK_MATCH(258, 1, 0);
      if (s_here <= 262) {
        uint32_t h3 = hash3(data[pos], data[pos + 1], data[pos + 2]);
        prev3[pos & WIN_MASK] = head3[h3]; head3[h3] = pos;
        if (rem >= 4) {
          uint32_t h4 = hash4_ptr(data + pos);
          prev4[pos & WIN_MASK] = head4[h4]; head4[h4] = pos;
          if (rem >= 6) {
            uint32_t h6 = hash6_ptr(data + pos);
            prev6[pos & WIN_MASK] = head6[h6]; head6[h6] = pos;
          }
        }
        uint32_t h2 = (255U << 8) | data[pos];
        prev2[pos & WIN_MASK] = head2[h2]; head2[h2] = pos;
      }
      continue;
    }

    // Fast path: 258-byte bpp-repeat at d=bpp
    if (has_bpp && same_bpp[i] >= 258) {
      if (pos > 0 && data[pos] == data[pos - 1] && s_here >= 3) {
        int l1 = s_here < 258 ? s_here : 258;
        matches[m_count++] = PACK_MATCH(l1, 1, 0);
      }
      matches[m_count++] = PACK_MATCH(258, bpp, DIST_TO_SYM[bpp]);
      if (same_bpp[i] <= 262) {
        uint8_t b0 = data[pos], b1 = data[pos + 1], b2 = data[pos + 2];
        uint32_t h3 = hash3(b0, b1, b2);
        prev3[pos & WIN_MASK] = head3[h3]; head3[h3] = pos;
        if (rem >= 4) {
          uint8_t b3 = data[pos + 3];
          uint32_t h4 = hash4_ptr(data + pos);
          prev4[pos & WIN_MASK] = head4[h4]; head4[h4] = pos;
          uint32_t hb = hashB_vals(255, b0, b1, b2, b3);
          prevB[pos & WIN_MASK] = headB[hb]; headB[hb] = pos;
          if (rem >= 6) {
            uint32_t h6 = hash6_ptr(data + pos);
            prev6[pos & WIN_MASK] = head6[h6]; head6[h6] = pos;
          }
        }
      }
      continue;
    }

    int max_len = rem < 258 ? rem : 258;
    const uint8_t *dp = data + pos;
    uint8_t b0 = dp[0], b1 = dp[1], b2 = dp[2];
    int row_l = has_row ? (same_row[i] < max_len ? same_row[i] : max_len) : 0;

    uint32_t ds_mask = 0;
    int best_len = 2;
    int has_d1 = 0;

    if (pos >= 1 && data[pos - 1] == b0 && b0 == b1 && b0 == b2) {
      int l = s_here < max_len ? s_here : max_len;
      if (l >= 3) {
        best_len = l;
        has_d1 = 1;
        record_ds(&ds_mask, ds_len, ds_dist, l, 1);
      }
    }
    if (has_bpp && same_bpp[i] >= 3) {
      int l = same_bpp[i] < max_len ? same_bpp[i] : max_len;
      if (l > best_len) best_len = l;
      record_ds(&ds_mask, ds_len, ds_dist, l, bpp);
    }
    if (row_l >= 3) {
      record_ds(&ds_mask, ds_len, ds_dist, row_l, row_bytes);
    }
    for (int si = 0; si < n_close; si++) {
      int sd = close_strides[si];
      if (pos >= sd) {
        const uint8_t *sp = dp - sd;
        if (sp[0] == b0 && sp[1] == b1 && sp[2] == b2) {
          int l = match_len_fast(sp, dp, 3, max_len);
          record_ds(&ds_mask, ds_len, ds_dist, l, sd);
          if (sd <= bpp * 3 && l > best_len) best_len = l;
        }
      }
    }
    if (row_l < max_len && best_len < max_len) {
      for (int si = 0; si < n_far; si++) {
        int sd = far_strides[si];
        if (pos >= sd) {
          const uint8_t *sp = dp - sd;
          if (sp[0] == b0 && sp[1] == b1 && sp[2] == b2) {
            int l = match_len_fast(sp, dp, 3, max_len);
            record_ds(&ds_mask, ds_len, ds_dist, l, sd);
          }
        }
      }
    }

    uint32_t h3 = hash3(b0, b1, b2);
    int min_pos = pos > WIN_SIZE ? pos - WIN_SIZE : 0;
    int search_min = (row_l == max_len && pos >= row_bytes && pos - row_bytes > min_pos)
                     ? (pos - row_bytes) : min_pos;

    // 3-byte hash lookup for closest length >= 3 match (run even if a farther stride matched)
    if (!has_d1 && (best_len < 3 || (has_bpp && best_len == 3))) {
      int p = head3[h3];
      int steps3 = (row_l == max_len) ? 12 : (max_chain < 48 ? max_chain : 48);
      while (p >= search_min && steps3-- > 0) {
        if (data[p] == b0 && data[p + 1] == b1 && data[p + 2] == b2) {
          int l = match_len_fast(data + p, dp, 3, max_len);
          if (l > best_len) best_len = l;
          record_ds(&ds_mask, ds_len, ds_dist, l, pos - p);
          break;
        }
        int next = prev3[p & WIN_MASK];
        if (next >= p) break;
        p = next;
      }
    }

    // 4-byte + run-hash (h2/hB) + exact head4->head6 handoff
    if (max_len >= 4) {
      uint8_t b3 = dp[3];
      uint32_t h4 = hash4_ptr(dp);
      if (best_len < max_len) {
        int chain_limit = (row_l == max_len) ? (max_chain < 24 ? max_chain : 24) : max_chain;
        int use_h2 = 0, use_hB = 0;
        int p = head4[h4];
        int h4_exhausted = 0;

        if (s_here >= 4 && s_here >= best_len) {
          int s_key = s_here > 255 ? 255 : s_here;
          uint32_t h2 = ((uint32_t)s_key << 8) | b0;
          if (head2[h2] >= search_min) {
            int steps1 = 20;
            uint8_t se = dp[best_len], sem1 = dp[best_len - 1];
            while (p >= search_min && steps1-- > 0) {
              const uint8_t *pp = data + p;
              if (pp[best_len] == se && pp[best_len - 1] == sem1 &&
                  pp[0] == b0 && pp[1] == b1 && pp[2] == b2 && pp[3] == b3) {
                int l = match_len_fast(pp, dp, 4, max_len);
                if (l > best_len) {
                  best_len = l;
                  record_ds(&ds_mask, ds_len, ds_dist, l, pos - p);
                  if (best_len == max_len) break;
                  se = dp[best_len]; sem1 = dp[best_len - 1];
                }
              }
              int next = prev4[p & WIN_MASK];
              if (next >= p) { p = -1; break; }
              p = next;
            }
            p = head2[h2];
            use_h2 = 1;
          }
        }

        if (!use_h2 && row_l < max_len && best_len < max_len && has_bpp &&
            same_bpp[i] >= bpp * 2 && same_bpp[i] >= best_len) {
          int sb_key = same_bpp[i] > 255 ? 255 : same_bpp[i];
          uint32_t hb = hashB_vals(sb_key, b0, b1, b2, b3);
          if (headB[hb] >= search_min) {
            int stepsB = 20;
            uint8_t se = dp[best_len], sem1 = dp[best_len - 1];
            while (p >= search_min && stepsB-- > 0) {
              const uint8_t *pp = data + p;
              if (pp[best_len] == se && pp[best_len - 1] == sem1 &&
                  pp[0] == b0 && pp[1] == b1 && pp[2] == b2 && pp[3] == b3) {
                int l = match_len_fast(pp, dp, 4, max_len);
                if (l > best_len) {
                  best_len = l;
                  record_ds(&ds_mask, ds_len, ds_dist, l, pos - p);
                  if (best_len == max_len) break;
                  se = dp[best_len]; sem1 = dp[best_len - 1];
                }
              }
              int next = prev4[p & WIN_MASK];
              if (next >= p) { p = -1; break; }
              p = next;
            }
            p = headB[hb];
            use_hB = 1;
          }
        }

        // Exact handoff: when !use_h2 && !use_hB && max_len >= 6, once best_len >= 6 any
        // strictly longer match (>= 7) MUST match bytes 0..5, so head6 sees every single one!
        int do_h6_handoff = (!use_h2 && !use_hB && max_len >= 6 && row_l < max_len);
        if (best_len < max_len && !(do_h6_handoff && best_len >= 6)) {
          int chain = do_h6_handoff ? (chain_limit > 96 ? 96 : chain_limit) : chain_limit;
          const int32_t *chain_arr = use_h2 ? prev2 : (use_hB ? prevB : prev4);
          int l_start = (use_h2 && s_here <= 255) ? s_here : 4;
          uint8_t se = dp[best_len], sem1 = dp[best_len - 1];
          while (p >= search_min && chain > 0) {
            chain--;
            const uint8_t *pp = data + p;
            if (pp[best_len] == se && pp[best_len - 1] == sem1 &&
                pp[0] == b0 && pp[1] == b1 && pp[2] == b2 && pp[3] == b3) {
              int l = match_len_fast(pp, dp, l_start, max_len);
              if (l > best_len) {
                best_len = l;
                record_ds(&ds_mask, ds_len, ds_dist, l, pos - p);
                if (best_len == max_len || (do_h6_handoff && best_len >= 6)) break;
                se = dp[best_len]; sem1 = dp[best_len - 1];
              }
            }
            int next = chain_arr[p & WIN_MASK];
            if (next >= p) { p = -1; break; }
            p = next;
          }
          if (!use_h2 && !use_hB && p < search_min && best_len < 6) h4_exhausted = 1;
        }

        // 6-byte hash lookup: finds all >=6 matches across deep 4-byte collisions
        if (!h4_exhausted && !use_h2 && max_len >= 6 && best_len < max_len && row_l < max_len) {
          uint8_t b4 = dp[4], b5 = dp[5];
          uint32_t h6 = hash6_ptr(dp);
          int p6 = head6[h6];
          int chain6 = use_hB ? (chain_limit >> 2) : chain_limit;
          int cur_best = best_len < 5 ? 5 : best_len;
          uint8_t se6 = dp[cur_best], se6m1 = dp[cur_best - 1];
          while (p6 >= search_min && chain6-- > 0) {
            const uint8_t *pp = data + p6;
            if (pp[cur_best] == se6 && pp[cur_best - 1] == se6m1 &&
                pp[0] == b0 && pp[1] == b1 && pp[2] == b2 && pp[3] == b3 &&
                pp[4] == b4 && pp[5] == b5) {
              int l = match_len_fast(pp, dp, 6, max_len);
              if (l > best_len) {
                best_len = l;
                cur_best = l;
                record_ds(&ds_mask, ds_len, ds_dist, l, pos - p6);
                if (best_len == max_len) break;
                se6 = dp[cur_best]; se6m1 = dp[cur_best - 1];
              }
            }
            int next = prev6[p6 & WIN_MASK];
            if (next >= p6) break;
            p6 = next;
          }
        }
      }

      prev4[pos & WIN_MASK] = head4[h4];
      head4[h4] = pos;
      if (max_len >= 6) {
        uint32_t h6 = hash6_ptr(dp);
        prev6[pos & WIN_MASK] = head6[h6];
        head6[h6] = pos;
      }
    }

    prev3[pos & WIN_MASK] = head3[h3];
    head3[h3] = pos;
    if (s_here >= 3) {
      int s_key = s_here > 255 ? 255 : s_here;
      uint32_t h2 = ((uint32_t)s_key << 8) | b0;
      prev2[pos & WIN_MASK] = head2[h2];
      head2[h2] = pos;
    }
    if (has_bpp && same_bpp[i] >= bpp * 2 && max_len >= 4) {
      int sb_key = same_bpp[i] > 255 ? 255 : same_bpp[i];
      uint32_t hb = hashB_vals(sb_key, b0, b1, b2, dp[3]);
      prevB[pos & WIN_MASK] = headB[hb];
      headB[hb] = pos;
    }

    if (ds_mask) {
      int cnt = 0;
      uint32_t mask = ds_mask;
      while (mask) {
        int ds = __builtin_ctz(mask);
        mask &= mask - 1;
        loc_m[cnt++] = PACK_MATCH(ds_len[ds], ds_dist[ds], ds);
      }
      for (int a = 1; a < cnt; a++) {
        uint32_t mv = loc_m[a];
        uint32_t ml = M_LEN(mv);
        uint32_t md = M_DSYM(mv);
        int j = a - 1;
        while (j >= 0 && (M_LEN(loc_m[j]) > ml || (M_LEN(loc_m[j]) == ml && M_DSYM(loc_m[j]) > md))) {
          loc_m[j + 1] = loc_m[j];
          j--;
        }
        loc_m[j + 1] = mv;
      }
      memcpy(matches + m_count, loc_m, (size_t)cnt * sizeof(uint32_t));
      m_count += cnt;
    }
  }
  match_off[B] = m_count;
  mc->m_count = m_count;

  // Compute same-distance contiguous 258-byte runs
  uint16_t *run258 = mc->run258;
  int r258 = 0, prev_d = -1;
  for (int i = B - 1; i >= 0; i--) {
    int ms = match_off[i], me = match_off[i + 1];
    if (me > ms) {
      uint32_t last = matches[me - 1];
      if (M_LEN(last) == 258) {
        int d = (int)M_DIST(last);
        if (d == prev_d) r258 = r258 < 600 ? r258 + 1 : 600;
        else r258 = 1;
        prev_d = d;
        run258[i] = (uint16_t)r258;
        continue;
      }
    }
    r258 = 0;
    prev_d = -1;
    run258[i] = 0;
  }

  return OK;
}

// ---------------------------------------------------------------- Full Exact-Pareto Forward DP

typedef struct {
  int type;         // 0=stored, 1=fixed, 2=dynamic
  int64_t bits;
  uint16_t *lit_len;
  uint16_t *dist;
  int count;
  uint8_t ll_lens[286];
  uint8_t d_lens[30];
  int b_start;
  int b_end;
} OptBlock;

static void free_opt_block(OptBlock *b) {
  free(b->lit_len);
  free(b->dist);
  memset(b, 0, sizeof(*b));
}

typedef struct {
  uint32_t *costs;
  uint32_t *path;    // (dist << 16) | len
  uint16_t *rev_ll;
  uint16_t *rev_d;
  int cap;
} DpScratch;

static void free_dp_scratch(DpScratch *s) {
  free(s->costs);
  free(s->path);
  free(s->rev_ll);
  free(s->rev_d);
  memset(s, 0, sizeof(*s));
}

static int ensure_dp_scratch(DpScratch *s, int n) {
  if (n <= s->cap) return OK;
  uint32_t *c = (uint32_t *)realloc(s->costs, (size_t)(n + 1) * sizeof(uint32_t));
  if (!c) return ERR_OOM;
  s->costs = c;
  uint32_t *p = (uint32_t *)realloc(s->path, (size_t)(n + 1) * sizeof(uint32_t));
  if (!p) return ERR_OOM;
  s->path = p;
  uint16_t *rl = (uint16_t *)realloc(s->rev_ll, (size_t)n * sizeof(uint16_t));
  if (!rl) return ERR_OOM;
  s->rev_ll = rl;
  uint16_t *rd = (uint16_t *)realloc(s->rev_d, (size_t)n * sizeof(uint16_t));
  if (!rd) return ERR_OOM;
  s->rev_d = rd;
  s->cap = n;
  return OK;
}

static inline void relax_exact_sse(uint32_t * restrict cp, uint32_t * restrict pp,
                                   const uint32_t * restrict len_cost,
                                   int l_start, int e_len, uint32_t d_hi, uint32_t bc) {
  int l = l_start;
#ifdef __SSE2__
  __m128i v_bc = _mm_set1_epi32((int)bc);
  __m128i v_path = _mm_setr_epi32((int)(d_hi | (uint32_t)l),
                                  (int)(d_hi | (uint32_t)(l + 1)),
                                  (int)(d_hi | (uint32_t)(l + 2)),
                                  (int)(d_hi | (uint32_t)(l + 3)));
  __m128i v_step4 = _mm_set1_epi32(4);
  for (; l + 3 <= e_len; l += 4) {
    __m128i v_lc = _mm_loadu_si128((const __m128i *)(len_cost + l));
    __m128i v_cand = _mm_add_epi32(v_bc, v_lc);
    __m128i v_cur = _mm_loadu_si128((const __m128i *)(cp + l));
    __m128i v_mask = _mm_cmpgt_epi32(v_cur, v_cand);
    __m128i v_new_c = _mm_or_si128(_mm_and_si128(v_mask, v_cand), _mm_andnot_si128(v_mask, v_cur));
    _mm_storeu_si128((__m128i *)(cp + l), v_new_c);
    __m128i v_old_p = _mm_loadu_si128((const __m128i *)(pp + l));
    __m128i v_new_p = _mm_or_si128(_mm_and_si128(v_mask, v_path), _mm_andnot_si128(v_mask, v_old_p));
    _mm_storeu_si128((__m128i *)(pp + l), v_new_p);
    v_path = _mm_add_epi32(v_path, v_step4);
  }
#endif
  for (; l <= e_len; l++) {
    uint32_t mc_l = bc + len_cost[l];
    if (mc_l < cp[l]) {
      cp[l] = mc_l;
      pp[l] = d_hi | (uint32_t)l;
    }
  }
}

static void dp_forward_pass(const uint8_t *data, int b_start, int sub_off, int sub_len, int bpp,
                            uint32_t * restrict costs, uint32_t * restrict path,
                            const uint32_t lit_cost[256], const uint32_t len_cost[259],
                            const uint32_t dist_sym_cost[30], const MatchCache *mc) {
  const int32_t *match_off = mc->match_off;
  const uint32_t *matches = mc->matches;
  const uint16_t *run258 = mc->run258;
  const uint8_t *base_ptr = data + b_start + sub_off;
  const uint32_t len258_cost = len_cost[258];

  uint16_t p_len[32];
  uint16_t p_dist[32];
  uint32_t p_dc[32];

  for (int i = 0; i < sub_len; i++) {
    int ci = sub_off + i;
    uint32_t c0 = costs[i];
    int rem = sub_len - i;

    uint32_t c_lit = c0 + lit_cost[base_ptr[i]];
    if (c_lit < costs[i + 1]) {
      costs[i + 1] = c_lit;
      path[i + 1] = 1U;
    }

    int ms = match_off[ci];
    int me = match_off[ci + 1];
    if (ms == me || rem < 3) continue;

    // Deep contiguous same-distance 258-byte run fast path:
    //   - for d <= bpp: active when >= 16 bytes inside a >16-byte run
    //   - for d >  bpp: active ONLY deep inside a >64-byte vertical/far run (while still
    //     relaxing all strictly cheaper shorter matches in full!)
    int r258 = run258[ci];
    if (r258 > 16 && rem >= 258 && i >= 16 && run258[ci - 1] > 16) {
      int last_idx = me - 1;
      uint32_t last = matches[last_idx];
      uint32_t d258 = M_DIST(last);
      int far_ok = ((int)d258 <= bpp) || (r258 > 64 && i >= 32 && run258[ci - 16] > 64);
      if (far_ok) {
        uint32_t dc258 = dist_sym_cost[M_DSYM(last)];
        uint32_t bc258 = c0 + dc258;
        uint32_t mc258 = bc258 + len258_cost;
        if (mc258 < costs[i + 258]) {
          costs[i + 258] = mc258;
          path[i + 258] = (d258 << 16) | 258U;
        }
        if (r258 <= 20 || rem <= 262) {
          for (int l = 255; l <= 257; l++) {
            uint32_t mcl = bc258 + len_cost[l];
            if (mcl < costs[i + l]) {
              costs[i + l] = mcl;
              path[i + l] = (d258 << 16) | (uint32_t)l;
            }
          }
        }
        if ((int)d258 > bpp) {
          if (r258 < 258) {
            int l_start = r258 - 2 >= 3 ? r258 - 2 : 3;
            int l_end = r258 + 1 < 258 ? r258 + 1 : 257;
            for (int l = l_start; l <= l_end; l++) {
              uint32_t mcl = bc258 + len_cost[l];
              if (mcl < costs[i + l]) {
                costs[i + l] = mcl;
                path[i + l] = (d258 << 16) | (uint32_t)l;
              }
            }
          }
          int prev_l = 2;
          for (int k = ms; k < last_idx; k++) {
            uint32_t mk = matches[k];
            int el = (int)M_LEN(mk);
            uint32_t dc = dist_sym_cost[M_DSYM(mk)];
            if (dc < dc258 && el > prev_l) {
              uint32_t d0_hi = M_DIST(mk) << 16;
              uint32_t bc = c0 + dc;
              relax_exact_sse(costs + i, path + i, len_cost, prev_l + 1, el, d0_hi, bc);
              prev_l = el;
            }
          }
        }
        continue;
      }
    }

    int n_match = me - ms;
    if (n_match == 1) {
      uint32_t m = matches[ms];
      int e_len = (int)M_LEN(m);
      if (e_len > rem) e_len = rem;
      if (e_len >= 3) {
        uint32_t d_hi = M_DIST(m) << 16;
        uint32_t bc = c0 + dist_sym_cost[M_DSYM(m)];
        relax_exact_sse(costs + i, path + i, len_cost, 3, e_len, d_hi, bc);
      }
      continue;
    }

    // Exact Pareto pruning across all matches sorted by len ASC
    int p_cnt = 0;
    uint32_t min_dc = DP_INF;
    for (int k = me - 1; k >= ms; k--) {
      uint32_t m = matches[k];
      int e_len = (int)M_LEN(m);
      if (e_len > rem) e_len = rem;
      if (e_len < 3) continue;
      uint32_t dc = dist_sym_cost[M_DSYM(m)];
      if (dc < min_dc) {
        min_dc = dc;
        if (p_cnt > 0 && p_len[p_cnt - 1] == (uint16_t)e_len) {
          p_dist[p_cnt - 1] = (uint16_t)M_DIST(m);
          p_dc[p_cnt - 1] = dc;
        } else {
          p_len[p_cnt] = (uint16_t)e_len;
          p_dist[p_cnt] = (uint16_t)M_DIST(m);
          p_dc[p_cnt] = dc;
          p_cnt++;
        }
      }
    }

    int prev_l = 2;
    for (int j = p_cnt - 1; j >= 0; j--) {
      int e_len = p_len[j];
      uint32_t d_hi = (uint32_t)p_dist[j] << 16;
      uint32_t bc = c0 + p_dc[j];
      relax_exact_sse(costs + i, path + i, len_cost, prev_l + 1, e_len, d_hi, bc);
      prev_l = e_len;
    }
  }
}

static void fill_entropy_costs(const double eff_ll[286], const double eff_d[30],
                               double unseen_ll_pen, double unseen_d_pen,
                               uint32_t lit_cost[256], uint32_t len_cost[259],
                               uint32_t dist_sym_cost[30]) {
  double sum_ll = 0.0, sum_d = 0.0;
  for (int i = 0; i < 286; i++) sum_ll += eff_ll[i];
  for (int i = 0; i < 30; i++) sum_d += eff_d[i];
  double log_ll = sum_ll > 0.0 ? fast_log2(sum_ll) : 8.0;
  double log_d = sum_d > 0.0 ? fast_log2(sum_d) : 5.0;
  for (int i = 0; i < 256; i++) {
    double f = eff_ll[i];
    double c = (f > 0.0) ? (log_ll - fast_log2(f)) : (log_ll + unseen_ll_pen);
    if (c < 0.5) c = 0.5;
    lit_cost[i] = round_u32(c * COST_SCALE);
  }
  for (int l = 3; l <= 258; l++) {
    double f = eff_ll[LEN_TO_SYM[l]];
    double c = (f > 0.0) ? (log_ll - fast_log2(f)) : (log_ll + unseen_ll_pen);
    if (c < 0.5) c = 0.5;
    len_cost[l] = round_u32((c + (double)LEN_TO_EXTRA[l]) * COST_SCALE);
  }
  for (int d = 0; d < 30; d++) {
    double f = eff_d[d];
    double c = (f > 0.0) ? (log_d - fast_log2(f)) : (log_d + unseen_d_pen);
    if (c < 0.5) c = 0.5;
    dist_sym_cost[d] = round_u32((c + (double)DIST_EXTRA[d]) * COST_SCALE);
  }
}

static int run_optimal_dp(const uint8_t *data, int b_start, int sub_off, int sub_len, int bpp,
                          int num_iters, const int32_t init_ll[286], const int32_t init_d[30],
                          const MatchCache *mc, DpScratch *scr, int allow_lit_probe, OptBlock *out) {
  memset(out, 0, sizeof(*out));
  out->bits = BITS_INF;
  out->type = 2;
  out->b_start = b_start + sub_off;
  out->b_end = b_start + sub_off + sub_len;

  if (ensure_dp_scratch(scr, sub_len) != OK) return ERR_OOM;

  uint32_t lit_cost[256], len_cost[259], dist_sym_cost[30];
  uint32_t prev_lit_cost[256], prev_len_cost[259], prev_dist_cost[30];
  memset(len_cost, 0, sizeof(len_cost));
  memset(prev_len_cost, 0, sizeof(prev_len_cost));
  int have_prev_costs = 0;
  int32_t ll_freq[286], d_freq[30];
  double prev_ll[286], prev_d[30], best_ll_f[286], best_d_f[30], eff_ll[286], eff_d[30];
  uint8_t cur_ll_lens[286], cur_d_lens[30];

  for (int i = 0; i < 286; i++) prev_ll[i] = best_ll_f[i] = (double)init_ll[i];
  for (int i = 0; i < 30; i++) prev_d[i] = best_d_f[i] = (double)init_d[i];
  fill_entropy_costs(prev_ll, prev_d, 1.0, 1.0, lit_cost, len_cost, dist_sym_cost);

  uint32_t rng = (uint32_t)(0x12345678U ^ (uint32_t)sub_len ^ ((uint32_t)sub_off << 3)) | 1U;
  int no_improve = 0;
  int polish_stage = 0;
  int64_t polish_bits_before = 0;
  int pure_lit_checked = 0;
  int do_lit_probe = (allow_lit_probe && sub_len >= 512 && num_iters >= 3);
  int64_t basin0_bits = BITS_INF;

  for (int iter = 0; iter < num_iters; iter++) {
    if (iter == 1 && do_lit_probe) {
      int32_t raw_cnt[256];
      memset(raw_cnt, 0, sizeof(raw_cnt));
      const uint8_t *sp = data + b_start + sub_off;
      for (int j = 0; j < sub_len; j++) raw_cnt[sp[j]]++;
      double log_l = fast_log2((double)(sub_len + 30));
      double log_d1 = fast_log2(30.0);
      for (int i = 0; i < 256; i++) {
        double c = raw_cnt[i] > 0 ? (log_l - fast_log2((double)raw_cnt[i])) : (log_l + 2.0);
        if (c < 0.5) c = 0.5;
        lit_cost[i] = round_u32(c * COST_SCALE);
      }
      for (int l = 3; l <= 258; l++) {
        len_cost[l] = round_u32((log_l + (double)LEN_TO_EXTRA[l]) * COST_SCALE);
      }
      for (int d = 0; d < 30; d++) {
        dist_sym_cost[d] = round_u32((log_d1 + (double)DIST_EXTRA[d]) * COST_SCALE);
      }
    }

    if (have_prev_costs && polish_stage >= 1 &&
        memcmp(lit_cost, prev_lit_cost, sizeof(lit_cost)) == 0 &&
        memcmp(len_cost + 3, prev_len_cost + 3, 256 * sizeof(uint32_t)) == 0 &&
        memcmp(dist_sym_cost, prev_dist_cost, sizeof(dist_sym_cost)) == 0) {
      break;
    }
    memcpy(prev_lit_cost, lit_cost, sizeof(lit_cost));
    memcpy(prev_len_cost, len_cost, sizeof(len_cost));
    memcpy(prev_dist_cost, dist_sym_cost, sizeof(dist_sym_cost));
    have_prev_costs = 1;

    for (int k = 0; k <= sub_len; k++) scr->costs[k] = DP_INF;
    scr->costs[0] = 0;

    dp_forward_pass(data, b_start, sub_off, sub_len, bpp,
                    scr->costs, scr->path, lit_cost, len_cost, dist_sym_cost, mc);

    int cnt = 0, cur = sub_len;
    int64_t extra_bits = 0;
    memset(ll_freq, 0, sizeof(ll_freq));
    memset(d_freq, 0, sizeof(d_freq));
    while (cur > 0) {
      uint32_t pe = scr->path[cur];
      uint16_t l = (uint16_t)(pe & 0xffffU);
      uint16_t d = (uint16_t)(pe >> 16);
      cur -= l;
      if (l == 1) {
        uint8_t lit = data[b_start + sub_off + cur];
        scr->rev_ll[cnt] = lit;
        scr->rev_d[cnt] = 0;
        ll_freq[lit]++;
      } else {
        scr->rev_ll[cnt] = (uint16_t)(256 + l);
        scr->rev_d[cnt] = d;
        ll_freq[LEN_TO_SYM[l]]++;
        d_freq[DIST_TO_SYM[d]]++;
        extra_bits += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
      }
      cnt++;
    }
    ll_freq[256] = 1;

    int64_t dyn_bits = calc_block_dyn_bits(ll_freq, d_freq, extra_bits, cur_ll_lens, cur_d_lens, 1);
    int64_t fix_bits = calc_block_fixed_bits(ll_freq, d_freq, extra_bits);
    int64_t stored_bits = (sub_len <= 65535) ? (3 + 7 + 32 + (int64_t)sub_len * 8) : BITS_INF;

    int64_t iter_bits = dyn_bits;
    int iter_type = 2;
    if (fix_bits < iter_bits) { iter_bits = fix_bits; iter_type = 1; }
    if (stored_bits < iter_bits) { iter_bits = stored_bits; iter_type = 0; }

    if (iter_bits < out->bits) {
      uint16_t *nll = (uint16_t *)malloc((size_t)cnt * sizeof(uint16_t));
      uint16_t *nd = (uint16_t *)malloc((size_t)cnt * sizeof(uint16_t));
      if (!nll || !nd) {
        free(nll); free(nd); free_opt_block(out);
        return ERR_OOM;
      }
      for (int j = 0; j < cnt; j++) {
        nll[j] = scr->rev_ll[cnt - 1 - j];
        nd[j] = scr->rev_d[cnt - 1 - j];
      }
      free(out->lit_len);
      free(out->dist);
      out->lit_len = nll;
      out->dist = nd;
      out->count = cnt;
      out->bits = iter_bits;
      out->type = iter_type;
      memcpy(out->ll_lens, cur_ll_lens, 286);
      memcpy(out->d_lens, cur_d_lens, 30);
      for (int i = 0; i < 286; i++) best_ll_f[i] = (double)ll_freq[i];
      for (int i = 0; i < 30; i++) best_d_f[i] = (double)d_freq[i];
      no_improve = 0;
    } else {
      no_improve++;
    }

    int lit_sym_cnt = 0;
    for (int i = 0; i < 256; i++) lit_sym_cnt += ll_freq[i];
    if (!pure_lit_checked && (cnt - lit_sym_cnt) * 20 < cnt) {
      pure_lit_checked = 1;
      int32_t pll[286], pd[30];
      memset(pll, 0, sizeof(pll));
      memset(pd, 0, sizeof(pd));
      const uint8_t *sp = data + b_start + sub_off;
      for (int j = 0; j < sub_len; j++) pll[sp[j]]++;
      pll[256] = 1;
      uint8_t pll_l[286], pd_l[30];
      int64_t pdyn = calc_block_dyn_bits(pll, pd, 0, pll_l, pd_l, 1);
      int64_t pfix = calc_block_fixed_bits(pll, pd, 0);
      int64_t pbits = pdyn < pfix ? pdyn : pfix;
      if (pbits < out->bits) {
        uint16_t *nll = (uint16_t *)malloc((size_t)sub_len * sizeof(uint16_t));
        uint16_t *nd = (uint16_t *)calloc((size_t)sub_len, sizeof(uint16_t));
        if (!nll || !nd) {
          free(nll); free(nd); free_opt_block(out);
          return ERR_OOM;
        }
        for (int j = 0; j < sub_len; j++) nll[j] = sp[j];
        free(out->lit_len);
        free(out->dist);
        out->lit_len = nll;
        out->dist = nd;
        out->count = sub_len;
        out->bits = pbits;
        out->type = pdyn < pfix ? 2 : 1;
        memcpy(out->ll_lens, pll_l, 286);
        memcpy(out->d_lens, pd_l, 30);
        for (int i = 0; i < 286; i++) best_ll_f[i] = (double)pll[i];
        for (int i = 0; i < 30; i++) best_d_f[i] = 0.0;
      }
    }

    if (polish_stage >= 4) break;
    int enter_polish = (polish_stage >= 1) ||
                       (iter >= num_iters - 3) ||
                       (iter >= 8 && no_improve >= 5);

    if (enter_polish && out->type == 2) {
      if (polish_stage >= 1 && !(out->bits < polish_bits_before)) break;
      polish_bits_before = out->bits;
      polish_stage++;
      for (int i = 0; i < 256; i++) {
        lit_cost[i] = (uint32_t)(out->ll_lens[i] > 0 ? out->ll_lens[i] : 16) * COST_SCALE;
      }
      for (int l = 3; l <= 258; l++) {
        int bl = out->ll_lens[LEN_TO_SYM[l]];
        len_cost[l] = (uint32_t)((bl > 0 ? bl : 16) + LEN_TO_EXTRA[l]) * COST_SCALE;
      }
      for (int d = 0; d < 30; d++) {
        int bd = out->d_lens[d];
        dist_sym_cost[d] = (uint32_t)((bd > 0 ? bd : 16) + DIST_EXTRA[d]) * COST_SCALE;
      }
    } else if (enter_polish) {
      break;
    } else {
      if (iter == 0) basin0_bits = iter_bits;
      if (iter == 1 && do_lit_probe) {
        if (iter_bits < basin0_bits) {
          for (int i = 0; i < 286; i++) prev_ll[i] = (double)ll_freq[i];
          for (int i = 0; i < 30; i++) prev_d[i] = (double)d_freq[i];
        } else {
          memcpy(prev_ll, best_ll_f, sizeof(prev_ll));
          memcpy(prev_d, best_d_f, sizeof(prev_d));
        }
      } else {
        double w_new = (no_improve == 0) ? 1.0 : 0.5;
        double w_old = 1.0 - w_new;
        for (int i = 0; i < 286; i++) prev_ll[i] = w_old * prev_ll[i] + w_new * (double)ll_freq[i];
        for (int i = 0; i < 30; i++) prev_d[i] = w_old * prev_d[i] + w_new * (double)d_freq[i];
      }

      int jitter = (iter >= 3 && no_improve >= 2);
      for (int i = 0; i < 286; i++) {
        double f = jitter ? (0.5 * best_ll_f[i] + 0.5 * prev_ll[i]) : prev_ll[i];
        if (jitter) {
          rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
          if ((rng & 15U) == 0) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            f = best_ll_f[rng % 286U];
          }
        }
        eff_ll[i] = f;
      }
      for (int i = 0; i < 30; i++) {
        double f = jitter ? (0.5 * best_d_f[i] + 0.5 * prev_d[i]) : prev_d[i];
        if (jitter) {
          rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
          if ((rng & 15U) == 0) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            f = best_d_f[rng % 30U];
          }
        }
        eff_d[i] = f;
      }
      fill_entropy_costs(eff_ll, eff_d, 2.0, 1.0, lit_cost, len_cost, dist_sym_cost);
    }
  }

  return OK;
}

static int make_block_from_syms(const uint16_t *sub_ll, const uint16_t *sub_d, int count,
                                OptBlock *out) {
  memset(out, 0, sizeof(*out));
  int32_t ll_f[286], d_f[30];
  memset(ll_f, 0, sizeof(ll_f));
  memset(d_f, 0, sizeof(d_f));
  int64_t eb = 0;
  for (int k = 0; k < count; k++) {
    uint16_t v = sub_ll[k];
    if (v < 256) {
      ll_f[v]++;
    } else {
      int l = v - 256;
      ll_f[LEN_TO_SYM[l]]++;
      d_f[DIST_TO_SYM[sub_d[k]]]++;
      eb += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[sub_d[k]];
    }
  }
  ll_f[256] = 1;
  int64_t db = calc_block_dyn_bits(ll_f, d_f, eb, out->ll_lens, out->d_lens, 1);
  int64_t fb = calc_block_fixed_bits(ll_f, d_f, eb);
  out->type = (fb < db) ? 1 : 2;
  out->bits = (fb < db) ? fb : db;
  out->count = count;
  out->lit_len = (uint16_t *)malloc((size_t)count * sizeof(uint16_t));
  out->dist = (uint16_t *)malloc((size_t)count * sizeof(uint16_t));
  if (!out->lit_len || !out->dist) {
    free_opt_block(out);
    return ERR_OOM;
  }
  memcpy(out->lit_len, sub_ll, (size_t)count * sizeof(uint16_t));
  memcpy(out->dist, sub_d, (size_t)count * sizeof(uint16_t));
  return OK;
}

static int refine_adjacent_boundary(OptBlock *a, OptBlock *b) {
  if (a->type == 0 || b->type == 0 || a->count < 40 || b->count < 40) return 0;
  int total = a->count + b->count;
  uint16_t *comb_ll = (uint16_t *)malloc((size_t)total * sizeof(uint16_t));
  uint16_t *comb_d = (uint16_t *)malloc((size_t)total * sizeof(uint16_t));
  if (!comb_ll || !comb_d) {
    free(comb_ll); free(comb_d);
    return 0;
  }
  memcpy(comb_ll, a->lit_len, (size_t)a->count * sizeof(uint16_t));
  memcpy(comb_ll + a->count, b->lit_len, (size_t)b->count * sizeof(uint16_t));
  memcpy(comb_d, a->dist, (size_t)a->count * sizeof(uint16_t));
  memcpy(comb_d + a->count, b->dist, (size_t)b->count * sizeof(uint16_t));

  int32_t l_ll[286], l_d[30], r_ll[286], r_d[30];
  memset(l_ll, 0, sizeof(l_ll)); memset(l_d, 0, sizeof(l_d));
  memset(r_ll, 0, sizeof(r_ll)); memset(r_d, 0, sizeof(r_d));
  int64_t l_ex = 0, r_ex = 0;

  for (int k = 0; k < a->count; k++) {
    uint16_t v = comb_ll[k];
    if (v < 256) l_ll[v]++;
    else {
      int l = v - 256, d = comb_d[k];
      l_ll[LEN_TO_SYM[l]]++; l_d[DIST_TO_SYM[d]]++;
      l_ex += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
    }
  }
  for (int k = a->count; k < total; k++) {
    uint16_t v = comb_ll[k];
    if (v < 256) r_ll[v]++;
    else {
      int l = v - 256, d = comb_d[k];
      r_ll[LEN_TO_SYM[l]]++; r_d[DIST_TO_SYM[d]]++;
      r_ex += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
    }
  }

  int cur_p = a->count;
  int best_p = cur_p;
  int64_t best_c = eval_hist_bits(l_ll, l_d, l_ex) + eval_hist_bits(r_ll, r_d, r_ex);
  l_ll[256] = 0; r_ll[256] = 0;

  const int steps[6] = { 512, 128, 32, 8, 2, 1 };
  for (int si = 0; si < 6; si++) {
    int step = steps[si];
    for (int dir = -1; dir <= 1; dir += 2) {
      for (int tries = 0; tries < 6; tries++) {
        int cand = best_p + dir * step;
        if (cand < 32 || cand > total - 32) break;
        while (cur_p < cand) {
          uint16_t v = comb_ll[cur_p];
          if (v < 256) { l_ll[v]++; r_ll[v]--; }
          else {
            int l = v - 256, d = comb_d[cur_p];
            uint16_t ls = LEN_TO_SYM[l]; uint8_t ds = DIST_TO_SYM[d];
            int eb = LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
            l_ll[ls]++; r_ll[ls]--; l_d[ds]++; r_d[ds]--;
            l_ex += eb; r_ex -= eb;
          }
          cur_p++;
        }
        while (cur_p > cand) {
          cur_p--;
          uint16_t v = comb_ll[cur_p];
          if (v < 256) { l_ll[v]--; r_ll[v]++; }
          else {
            int l = v - 256, d = comb_d[cur_p];
            uint16_t ls = LEN_TO_SYM[l]; uint8_t ds = DIST_TO_SYM[d];
            int eb = LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
            l_ll[ls]--; r_ll[ls]++; l_d[ds]--; r_d[ds]++;
            l_ex -= eb; r_ex += eb;
          }
        }
        int64_t c = eval_hist_bits(l_ll, l_d, l_ex) + eval_hist_bits(r_ll, r_d, r_ex);
        l_ll[256] = 0; r_ll[256] = 0;
        if (c < best_c) { best_c = c; best_p = cand; }
        else break;
      }
    }
  }

  int moved = 0;
  if (best_p != a->count) {
    OptBlock na, nb;
    if (make_block_from_syms(comb_ll, comb_d, best_p, &na) == OK) {
      if (make_block_from_syms(comb_ll + best_p, comb_d + best_p, total - best_p, &nb) == OK) {
        if (na.bits + nb.bits < a->bits + b->bits) {
          free_opt_block(a);
          free_opt_block(b);
          *a = na;
          *b = nb;
          moved = 1;
        } else {
          free_opt_block(&na);
          free_opt_block(&nb);
        }
      } else {
        free_opt_block(&na);
      }
    }
  }
  free(comb_ll);
  free(comb_d);
  return moved;
}

// ---------------------------------------------------------------- BitWriter & DEFLATE framing

typedef struct {
  uint8_t *buf;
  size_t pos;
  size_t cap;
  uint64_t acc;
  int bits;
  int oom;
} BitWriter;

static int bw_init(BitWriter *bw, size_t init_cap) {
  memset(bw, 0, sizeof(*bw));
  if (init_cap < 4096) init_cap = 4096;
  bw->buf = (uint8_t *)malloc(init_cap);
  if (!bw->buf) { bw->oom = 1; return ERR_OOM; }
  bw->cap = init_cap;
  return OK;
}

static int bw_ensure(BitWriter *bw, size_t extra) {
  if (bw->oom) return ERR_OOM;
  if (bw->pos + extra <= bw->cap) return OK;
  size_t nc = bw->cap * 2;
  while (nc < bw->pos + extra) nc *= 2;
  uint8_t *nb = (uint8_t *)realloc(bw->buf, nc);
  if (!nb) { bw->oom = 1; return ERR_OOM; }
  bw->buf = nb;
  bw->cap = nc;
  return OK;
}

static inline void bw_write_bits(BitWriter *bw, uint32_t val, int n_bits) {
  bw->acc |= ((uint64_t)val << bw->bits);
  bw->bits += n_bits;
  while (bw->bits >= 8) {
    if (bw->pos >= bw->cap && bw_ensure(bw, 4096) != OK) return;
    bw->buf[bw->pos++] = (uint8_t)(bw->acc & 0xffU);
    bw->acc >>= 8;
    bw->bits -= 8;
  }
}

static inline void bw_align_byte(BitWriter *bw) {
  if (bw->bits > 0) {
    if (bw->pos >= bw->cap && bw_ensure(bw, 64) != OK) return;
    bw->buf[bw->pos++] = (uint8_t)(bw->acc & 0xffU);
    bw->acc = 0;
    bw->bits = 0;
  }
}

static inline void bw_write_byte(BitWriter *bw, uint8_t b) {
  if (bw->pos >= bw->cap && bw_ensure(bw, 4096) != OK) return;
  bw->buf[bw->pos++] = b;
}

static void bw_write_bytes(BitWriter *bw, const uint8_t *src, size_t n) {
  if (bw_ensure(bw, n) != OK) return;
  memcpy(bw->buf + bw->pos, src, n);
  bw->pos += n;
}

static void write_block(BitWriter *bw, const OptBlock *blk, const uint8_t *data, int is_final) {
  uint32_t bfinal = is_final ? 1U : 0U;
  if (blk->type == 0) {
    bw_write_bits(bw, bfinal, 1);
    bw_write_bits(bw, 0, 2);
    bw_align_byte(bw);
    uint32_t len = (uint32_t)(blk->b_end - blk->b_start);
    bw_write_byte(bw, (uint8_t)(len & 0xffU));
    bw_write_byte(bw, (uint8_t)((len >> 8) & 0xffU));
    bw_write_byte(bw, (uint8_t)((~len) & 0xffU));
    bw_write_byte(bw, (uint8_t)(((~len) >> 8) & 0xffU));
    bw_write_bytes(bw, data + blk->b_start, len);
    return;
  }

  uint16_t ll_codes_buf[288], d_codes_buf[32];
  const uint16_t *ll_codes, *d_codes;
  const uint8_t *ll_lens, *d_lens;

  if (blk->type == 1) {
    bw_write_bits(bw, bfinal, 1);
    bw_write_bits(bw, 1, 2);
    ll_codes = FIXED_LL_CODES;
    ll_lens = FIXED_LL_LENS;
    d_codes = FIXED_D_CODES;
    d_lens = FIXED_D_LENS;
  } else {
    bw_write_bits(bw, bfinal, 1);
    bw_write_bits(bw, 2, 2);
    ll_lens = blk->ll_lens;
    d_lens = blk->d_lens;
    DynHeader hdr;
    calc_dyn_header(ll_lens, d_lens, 1, 1, &hdr);
    uint16_t cl_codes[19];
    build_canonical_codes(hdr.cl_lens, 19, cl_codes);
    bw_write_bits(bw, (uint32_t)(hdr.hlit - 257), 5);
    bw_write_bits(bw, (uint32_t)(hdr.hdist - 1), 5);
    bw_write_bits(bw, (uint32_t)(hdr.hclen - 4), 4);
    for (int i = 0; i < hdr.hclen; i++) bw_write_bits(bw, hdr.cl_lens[CL_ORDER[i]], 3);
    for (int i = 0; i < hdr.rle_len; i++) {
      uint8_t sym = hdr.rle_sym[i];
      bw_write_bits(bw, cl_codes[sym], hdr.cl_lens[sym]);
      if (sym == 16) bw_write_bits(bw, hdr.rle_extra[i], 2);
      else if (sym == 17) bw_write_bits(bw, hdr.rle_extra[i], 3);
      else if (sym == 18) bw_write_bits(bw, hdr.rle_extra[i], 7);
    }
    build_canonical_codes(ll_lens, 286, ll_codes_buf);
    build_canonical_codes(d_lens, 30, d_codes_buf);
    ll_codes = ll_codes_buf;
    d_codes = d_codes_buf;
  }

  const uint16_t *lit_len = blk->lit_len;
  const uint16_t *dist = blk->dist;
  int cnt = blk->count;
  for (int i = 0; i < cnt; i++) {
    uint16_t v = lit_len[i];
    if (v < 256) {
      bw_write_bits(bw, ll_codes[v], ll_lens[v]);
    } else {
      int len = v - 256;
      int d = dist[i];
      uint16_t ls = LEN_TO_SYM[len];
      bw_write_bits(bw, ll_codes[ls], ll_lens[ls]);
      uint8_t leb = LEN_TO_EXTRA[len];
      if (leb > 0) bw_write_bits(bw, LEN_TO_EVAL[len], leb);
      uint8_t ds = DIST_TO_SYM[d];
      bw_write_bits(bw, d_codes[ds], d_lens[ds]);
      uint8_t deb = DIST_TO_EXTRA[d];
      if (deb > 0) bw_write_bits(bw, DIST_TO_EVAL[d], deb);
    }
  }
  bw_write_bits(bw, ll_codes[256], ll_lens[256]);
}

// ---------------------------------------------------------------- Top-level Zopfli DEFLATE -> zlib

typedef struct {
  int b_start;
  int b_end;
  int32_t init_ll[286];
  int32_t init_d[30];
} BlockSpec;

static int zopfli_deflate_zlib(const uint8_t *data, size_t data_len,
                               int bpp, int row_bytes, int num_iters,
                               int max_chain, int max_blocks,
                               const int *extra_seeds, int n_extra_seeds,
                               uint8_t **out_buf, size_t *out_len) {
  init_tables();
  *out_buf = NULL;
  *out_len = 0;

  if (data_len > MAX_INPUT_BYTES) return ERR_LIMIT;

  if (data_len == 0) {
    uint8_t *empty = (uint8_t *)malloc(8);
    if (!empty) return ERR_OOM;
    static const uint8_t ZEMPTY[8] = { 0x78, 0xda, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01 };
    memcpy(empty, ZEMPTY, 8);
    *out_buf = empty;
    *out_len = 8;
    return OK;
  }

  int n = (int)data_len;
  if (bpp < 1 || bpp > 16) bpp = 1;
  if (row_bytes < 1 || row_bytes > n) row_bytes = 1;
  if (num_iters < 1) num_iters = 1;
  if (num_iters > 60) num_iters = 60;
  if (max_chain < 8) max_chain = 8;
  if (max_chain > 8192) max_chain = 8192;
  if (max_blocks < 1) max_blocks = 1;
  if (max_blocks > 128) max_blocks = 128;

  // 1. Seed splits from PNG filter bands + content transitions
  IntVec byte_seeds = { NULL, 0, 0 };
  int rc = extract_png_seed_splits(data, n, row_bytes, bpp, extra_seeds, n_extra_seeds, &byte_seeds);
  if (rc != OK) return rc;

  // 2. Fast lazy LZ77 for block splitting
  LazyLZ77 lazy;
  rc = run_fast_lazy_lz77(data, n, bpp, row_bytes, 64, &lazy);
  if (rc != OK) {
    free(byte_seeds.pos);
    return rc;
  }

  IntVec cand_sym_seeds = { NULL, 0, 0 };
  if (byte_seeds.len > 0) {
    int si = 0;
    for (int k = 0; k < byte_seeds.len; k++) {
      int target = byte_seeds.pos[k];
      while (si < lazy.num_syms && lazy.pos[si] < target) si++;
      if (si > 40 && si < lazy.num_syms - 40 &&
          (cand_sym_seeds.len == 0 || si - cand_sym_seeds.pos[cand_sym_seeds.len - 1] >= 40)) {
        if (iv_push(&cand_sym_seeds, si) != OK) {
          free(byte_seeds.pos); free(cand_sym_seeds.pos); free_lazy(&lazy);
          return ERR_OOM;
        }
      }
    }
  }

  // 3. Initial block splitting + exact 1D optimal DP partition on any remaining large intervals
  SplitList sym_splits;
  split_lz77_blocks(lazy.lit_len, lazy.dist, lazy.pos, row_bytes, lazy.num_syms, max_blocks,
                    NULL, 0, cand_sym_seeds.pos, cand_sym_seeds.len, &sym_splits);
  free(cand_sym_seeds.pos);

  int added_dp = 1;
  while (added_dp && sym_splits.count - 1 < max_blocks) {
    added_dp = 0;
    int rem_budget = max_blocks - (sym_splits.count - 1) + 1;
    if (rem_budget > 10) rem_budget = 10;
    for (int i = 0; i < sym_splits.count - 1; i++) {
      int l = sym_splits.pos[i], r = sym_splits.pos[i + 1];
      if (r - l < 1800) continue;
      int dp_pts[32];
      int dp_cnt = find_optimal_dp_partition(lazy.lit_len, lazy.dist, l, r, rem_budget, dp_pts);
      if (dp_cnt > 2) {
        int ins = dp_cnt - 2;
        if (sym_splits.count + ins <= 250) {
          for (int j = sym_splits.count - 1; j >= i + 1; j--) sym_splits.pos[j + ins] = sym_splits.pos[j];
          for (int k = 1; k < dp_cnt - 1; k++) sym_splits.pos[i + k] = dp_pts[k];
          sym_splits.count += ins;
          added_dp = 1;
          break;
        }
      }
    }
  }

  int spec_cap = sym_splits.count + (n / MAX_BLOCK_BYTES) + 8;
  BlockSpec *specs = (BlockSpec *)calloc((size_t)spec_cap, sizeof(BlockSpec));
  if (!specs) { free(byte_seeds.pos); free_lazy(&lazy); return ERR_OOM; }
  int n_specs = 0;

  for (int i = 0; i < sym_splits.count - 1; i++) {
    int sl = sym_splits.pos[i], sr = sym_splits.pos[i + 1];
    int b_start = (i == 0) ? 0 : lazy.pos[sl];
    int b_end = (i == sym_splits.count - 2) ? n : lazy.pos[sr];
    if (b_end <= b_start) continue;

    int32_t init_ll[286], init_d[30];
    memset(init_ll, 0, sizeof(init_ll));
    memset(init_d, 0, sizeof(init_d));
    for (int k = sl; k < sr; k++) {
      uint16_t v = lazy.lit_len[k];
      if (v < 256) init_ll[v]++;
      else {
        init_ll[LEN_TO_SYM[v - 256]]++;
        init_d[DIST_TO_SYM[lazy.dist[k]]]++;
      }
    }
    init_ll[256] = 1;

    int s = b_start;
    while (s < b_end) {
      int e = (b_end - s > MAX_BLOCK_BYTES) ? (s + MAX_BLOCK_BYTES) : b_end;
      if (n_specs >= spec_cap) {
        int nc = spec_cap * 2;
        BlockSpec *ns = (BlockSpec *)realloc(specs, (size_t)nc * sizeof(BlockSpec));
        if (!ns) { free(byte_seeds.pos); free(specs); free_lazy(&lazy); return ERR_OOM; }
        specs = ns;
        spec_cap = nc;
      }
      specs[n_specs].b_start = s;
      specs[n_specs].b_end = e;
      memcpy(specs[n_specs].init_ll, init_ll, sizeof(init_ll));
      memcpy(specs[n_specs].init_d, init_d, sizeof(init_d));
      n_specs++;
      s = e;
    }
  }
  free_lazy(&lazy);

  // 4. Per-block optimal DP + post-DP sub-block splitting (greedy + exact 1D DP) + sub-block re-DP
  HashState *hst = (HashState *)malloc(sizeof(HashState));
  if (!hst) { free(byte_seeds.pos); free(specs); return ERR_OOM; }
  hash_state_reset(hst);

  MatchCache mc;
  memset(&mc, 0, sizeof(mc));
  DpScratch scr;
  memset(&scr, 0, sizeof(scr));

  int out_cap = n_specs * 4 + 32;
  OptBlock *out_blocks = (OptBlock *)calloc((size_t)out_cap, sizeof(OptBlock));
  if (!out_blocks) { free(byte_seeds.pos); free(hst); free(specs); return ERR_OOM; }
  int n_out = 0;

  for (int i = 0; i < n_specs; i++) {
    int bs = specs[i].b_start;
    int be = specs[i].b_end;
    int B = be - bs;

    rc = build_block_match_cache(data, bs, be, bpp, row_bytes, max_chain, hst, &mc);
    if (rc != OK) goto fail;

    OptBlock blk;
    rc = run_optimal_dp(data, bs, 0, B, bpp, num_iters, specs[i].init_ll, specs[i].init_d,
                        &mc, &scr, 1, &blk);
    if (rc != OK) goto fail;

    int split_accepted = 0;
    if (blk.type != 0 && blk.count >= 260) {
      int32_t *sym_off = (int32_t *)malloc((size_t)(blk.count + 1) * sizeof(int32_t));
      if (!sym_off) { free_opt_block(&blk); rc = ERR_OOM; goto fail; }
      int32_t acc = 0;
      for (int k = 0; k < blk.count; k++) {
        sym_off[k] = acc;
        uint16_t v = blk.lit_len[k];
        acc += (v < 256) ? 1 : (int32_t)(v - 256);
      }
      sym_off[blk.count] = acc;

      int sub_seeds[64];
      int n_sub_seeds = 0;
      if (byte_seeds.len > 0) {
        int si = 0;
        for (int k = 0; k < byte_seeds.len && n_sub_seeds < 64; k++) {
          int bp = byte_seeds.pos[k];
          if (bp <= bs || bp >= be) continue;
          int rel = bp - bs;
          while (si < blk.count && sym_off[si] < rel) si++;
          if (si > 40 && si < blk.count - 40 &&
              (n_sub_seeds == 0 || si - sub_seeds[n_sub_seeds - 1] >= 40)) {
            sub_seeds[n_sub_seeds++] = si;
          }
        }
      }

      int sub_max = max_blocks < 10 ? max_blocks : 10;
      SplitList sub_sp;
      split_lz77_blocks(blk.lit_len, blk.dist, NULL, 1, blk.count, sub_max,
                        NULL, 0, sub_seeds, n_sub_seeds, &sub_sp);

      int64_t orig_est = estimate_lz77_range_bits(blk.lit_len, blk.dist, 0, blk.count);
      int64_t split_est = orig_est;
      if (sub_sp.count > 2) {
        split_est = 0;
        for (int j = 0; j < sub_sp.count - 1; j++) {
          split_est += estimate_lz77_range_bits(blk.lit_len, blk.dist, sub_sp.pos[j], sub_sp.pos[j + 1]);
        }
      }

      // Compare against exact 1D optimal DP partition (always escapes alternating-band traps!)
      if (blk.count >= 1000) {
        int dp_pts[32];
        int dp_cnt = find_optimal_dp_partition(blk.lit_len, blk.dist, 0, blk.count, sub_max, dp_pts);
        if (dp_cnt > 2) {
          SplitList dp_sp;
          split_lz77_blocks(blk.lit_len, blk.dist, NULL, 1, blk.count, sub_max,
                            dp_pts, dp_cnt, sub_seeds, n_sub_seeds, &dp_sp);
          int64_t dp_est = 0;
          for (int j = 0; j < dp_sp.count - 1; j++) {
            dp_est += estimate_lz77_range_bits(blk.lit_len, blk.dist, dp_sp.pos[j], dp_sp.pos[j + 1]);
          }
          if (dp_est < split_est) {
            sub_sp = dp_sp;
            split_est = dp_est;
          }
        }
      }

      if (sub_sp.count > 2 && split_est < orig_est - 16) {
        int n_sub = sub_sp.count - 1;
        OptBlock *sub_blks = (OptBlock *)calloc((size_t)n_sub, sizeof(OptBlock));
        if (!sub_blks) { free(sym_off); free_opt_block(&blk); rc = ERR_OOM; goto fail; }

        int64_t sub_total_bits = 0;
        int re_iters = num_iters < 6 ? num_iters : 6;
        int sub_ok = 1;
        for (int j = 0; j < n_sub; j++) {
          int sl = sub_sp.pos[j], sr = sub_sp.pos[j + 1];
          OptBlock raw_sub;
          if (make_block_from_syms(blk.lit_len + sl, blk.dist + sl, sr - sl, &raw_sub) != OK) {
            sub_ok = 0;
            break;
          }
          int b_off = sym_off[sl];
          int b_len = sym_off[sr] - b_off;
          int32_t sub_ll[286], sub_d[30];
          memset(sub_ll, 0, sizeof(sub_ll));
          memset(sub_d, 0, sizeof(sub_d));
          for (int k = sl; k < sr; k++) {
            uint16_t v = blk.lit_len[k];
            if (v < 256) sub_ll[v]++;
            else {
              sub_ll[LEN_TO_SYM[v - 256]]++;
              sub_d[DIST_TO_SYM[blk.dist[k]]]++;
            }
          }
          sub_ll[256] = 1;
          OptBlock re_blk;
          if (run_optimal_dp(data, bs, b_off, b_len, bpp, re_iters, sub_ll, sub_d,
                             &mc, &scr, 1, &re_blk) == OK) {
            if (re_blk.bits < raw_sub.bits) {
              free_opt_block(&raw_sub);
              sub_blks[j] = re_blk;
            } else {
              free_opt_block(&re_blk);
              sub_blks[j] = raw_sub;
            }
          } else {
            sub_blks[j] = raw_sub;
          }
          sub_total_bits += sub_blks[j].bits;
        }

        if (sub_ok && sub_total_bits < blk.bits) {
          if (n_out + n_sub > out_cap) {
            int nc = (out_cap + n_sub) * 2;
            OptBlock *nb = (OptBlock *)realloc(out_blocks, (size_t)nc * sizeof(OptBlock));
            if (!nb) {
              free(sym_off);
              for (int j = 0; j < n_sub; j++) free_opt_block(&sub_blks[j]);
              free(sub_blks); free_opt_block(&blk); rc = ERR_OOM; goto fail;
            }
            out_blocks = nb;
            out_cap = nc;
          }
          for (int j = 0; j < n_sub; j++) out_blocks[n_out++] = sub_blks[j];
          free(sub_blks);
          free_opt_block(&blk);
          split_accepted = 1;
        } else {
          for (int j = 0; j < n_sub; j++) free_opt_block(&sub_blks[j]);
          free(sub_blks);
        }
      }
      free(sym_off);
    }

    if (!split_accepted) {
      if (n_out >= out_cap) {
        int nc = out_cap * 2;
        OptBlock *nb = (OptBlock *)realloc(out_blocks, (size_t)nc * sizeof(OptBlock));
        if (!nb) { free_opt_block(&blk); rc = ERR_OOM; goto fail; }
        out_blocks = nb;
        out_cap = nc;
      }
      out_blocks[n_out++] = blk;
    }
  }

  free(byte_seeds.pos); byte_seeds.pos = NULL;
  free(hst); hst = NULL;
  free_match_cache(&mc);
  free_dp_scratch(&scr);
  free(specs); specs = NULL;

  // 5. Post-DP exact boundary refinement & adjacent block merging
  if (n_out > 1) {
    for (int outer = 0; outer < 2; outer++) {
      for (int pass = 0; pass < 2; pass++) {
        int moved = 0;
        for (int i = 0; i < n_out - 1; i++) {
          if (refine_adjacent_boundary(&out_blocks[i], &out_blocks[i + 1])) moved = 1;
        }
        if (!moved) break;
      }

      int any_merged = 0;
      int merged = 1;
      while (merged && n_out > 1) {
        merged = 0;
        for (int i = 0; i < n_out - 1; i++) {
          OptBlock *a = &out_blocks[i];
          OptBlock *b = &out_blocks[i + 1];
          if (a->type == 0 || b->type == 0) continue;
          int tot = a->count + b->count;
          uint16_t *cll = (uint16_t *)malloc((size_t)tot * sizeof(uint16_t));
          uint16_t *cd = (uint16_t *)malloc((size_t)tot * sizeof(uint16_t));
          if (!cll || !cd) { free(cll); free(cd); continue; }
          memcpy(cll, a->lit_len, (size_t)a->count * sizeof(uint16_t));
          memcpy(cll + a->count, b->lit_len, (size_t)b->count * sizeof(uint16_t));
          memcpy(cd, a->dist, (size_t)a->count * sizeof(uint16_t));
          memcpy(cd + a->count, b->dist, (size_t)b->count * sizeof(uint16_t));
          OptBlock mb;
          int mrc = make_block_from_syms(cll, cd, tot, &mb);
          free(cll); free(cd);
          if (mrc == OK) {
            if (mb.bits < a->bits + b->bits) {
              free_opt_block(a);
              free_opt_block(b);
              out_blocks[i] = mb;
              for (int j = i + 1; j < n_out - 1; j++) out_blocks[j] = out_blocks[j + 1];
              n_out--;
              merged = 1;
              any_merged = 1;
              break;
            } else {
              free_opt_block(&mb);
            }
          }
        }
      }
      if (!any_merged) break;
    }
  }

  // 6. Write zlib stream
  BitWriter bw;
  size_t est_cap = (data_len >> 3) + 4096;
  rc = bw_init(&bw, est_cap);
  if (rc != OK) goto fail;

  bw_write_byte(&bw, 0x78);
  bw_write_byte(&bw, 0xda);
  for (int i = 0; i < n_out; i++) {
    write_block(&bw, &out_blocks[i], data, i == n_out - 1);
  }
  bw_align_byte(&bw);
  uint32_t adl = calc_adler32(data, data_len);
  bw_write_byte(&bw, (uint8_t)((adl >> 24) & 0xffU));
  bw_write_byte(&bw, (uint8_t)((adl >> 16) & 0xffU));
  bw_write_byte(&bw, (uint8_t)((adl >> 8) & 0xffU));
  bw_write_byte(&bw, (uint8_t)(adl & 0xffU));

  for (int i = 0; i < n_out; i++) free_opt_block(&out_blocks[i]);
  free(out_blocks);

  if (bw.oom) {
    free(bw.buf);
    return ERR_OOM;
  }
  *out_buf = bw.buf;
  *out_len = bw.pos;
  return OK;

fail:
  free(byte_seeds.pos);
  free(hst);
  free_match_cache(&mc);
  free_dp_scratch(&scr);
  free(specs);
  if (out_blocks) {
    for (int i = 0; i < n_out; i++) free_opt_block(&out_blocks[i]);
    free(out_blocks);
  }
  return rc;
}

// ---------------------------------------------------------------- N-API addon front end

#ifdef NODE_ADDON
#define NAPI_VERSION 4
#include <node_api.h>

static napi_value throw_err(napi_env env, const char *msg) {
  napi_value e, m;
  napi_create_string_utf8(env, msg, NAPI_AUTO_LENGTH, &m);
  napi_create_error(env, NULL, m, &e);
  napi_throw(env, e);
  return NULL;
}

static int get_bytes_arg(napi_env env, napi_value v, const uint8_t **ptr, size_t *len) {
  bool is_buf = false;
  if (napi_is_buffer(env, v, &is_buf) == napi_ok && is_buf) {
    void *d = NULL;
    if (napi_get_buffer_info(env, v, &d, len) == napi_ok) {
      *ptr = (const uint8_t *)d;
      return OK;
    }
  }
  bool is_ta = false;
  if (napi_is_typedarray(env, v, &is_ta) == napi_ok && is_ta) {
    napi_typedarray_type t;
    size_t ta_len = 0, byte_off = 0;
    void *d = NULL;
    napi_value ab;
    if (napi_get_typedarray_info(env, v, &t, &ta_len, &d, &ab, &byte_off) == napi_ok &&
        t == napi_uint8_array) {
      *ptr = (const uint8_t *)d;
      *len = ta_len;
      return OK;
    }
  }
  return ERR_BADARG;
}

// deflateZlib(Buffer|Uint8Array raw, Number bpp, Number rowBytes, Number numIters, Number maxChain, Number maxBlocks[, Array seedSplits]) -> Buffer
static napi_value napi_deflate_zlib(napi_env env, napi_callback_info info) {
  size_t argc = 7;
  napi_value argv[7];
  if (napi_get_cb_info(env, info, &argc, argv, NULL, NULL) != napi_ok) return NULL;
  if (argc < 6) {
    return throw_err(env, "deflateZlib(raw, bpp, rowBytes, numIters, maxChain, maxBlocks) needs 6 arguments");
  }

  const uint8_t *raw = NULL;
  size_t raw_len = 0;
  if (get_bytes_arg(env, argv[0], &raw, &raw_len) != OK) {
    return throw_err(env, "deflateZlib: first argument must be a Buffer or Uint8Array");
  }

  int32_t bpp = 1, row_bytes = 1, num_iters = 15, max_chain = 512, max_blocks = 48;
  if (napi_get_value_int32(env, argv[1], &bpp) != napi_ok ||
      napi_get_value_int32(env, argv[2], &row_bytes) != napi_ok ||
      napi_get_value_int32(env, argv[3], &num_iters) != napi_ok ||
      napi_get_value_int32(env, argv[4], &max_chain) != napi_ok ||
      napi_get_value_int32(env, argv[5], &max_blocks) != napi_ok) {
    return throw_err(env, "deflateZlib: numeric arguments must be integers");
  }

  int *extra_seeds = NULL;
  int n_extra = 0;
  if (argc >= 7) {
    napi_valuetype vt;
    if (napi_typeof(env, argv[6], &vt) == napi_ok && vt == napi_object) {
      bool is_arr = false;
      if (napi_is_array(env, argv[6], &is_arr) == napi_ok && is_arr) {
        uint32_t alen = 0;
        if (napi_get_array_length(env, argv[6], &alen) == napi_ok && alen > 0) {
          if (alen > 512) alen = 512;
          extra_seeds = (int *)malloc((size_t)alen * sizeof(int));
          if (extra_seeds) {
            for (uint32_t k = 0; k < alen; k++) {
              napi_value elem;
              int32_t sv = 0;
              if (napi_get_element(env, argv[6], k, &elem) == napi_ok &&
                  napi_get_value_int32(env, elem, &sv) == napi_ok) {
                extra_seeds[n_extra++] = (int)sv;
              }
            }
          }
        }
      }
    }
  }

  uint8_t *out = NULL;
  size_t out_len = 0;
  int rc = zopfli_deflate_zlib(raw, raw_len, (int)bpp, (int)row_bytes,
                               (int)num_iters, (int)max_chain, (int)max_blocks,
                               extra_seeds, n_extra, &out, &out_len);
  free(extra_seeds);

  if (rc == ERR_LIMIT) return throw_err(env, "deflateZlib: input exceeds memory guard limit");
  if (rc != OK || !out || out_len < 6) {
    free(out);
    return throw_err(env, "deflateZlib: compression failed");
  }

  napi_value ret;
  napi_status st = napi_create_buffer_copy(env, out_len, out, NULL, &ret);
  free(out);
  if (st != napi_ok) return throw_err(env, "deflateZlib: buffer copy failed");
  return ret;
}

NAPI_MODULE_INIT() {
  tune_alloc();
  init_tables();
  napi_value fn;
  if (napi_create_function(env, "deflateZlib", NAPI_AUTO_LENGTH, napi_deflate_zlib, NULL, &fn) != napi_ok) {
    return NULL;
  }
  if (napi_set_named_property(env, exports, "deflateZlib", fn) != napi_ok) {
    return NULL;
  }
  return exports;
}
#endif // NODE_ADDON
