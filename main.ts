import { closeSync, fstatSync, mkdirSync, openSync, readdirSync, readSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { join } from 'node:path';
import { constants as ZC, deflateSync, inflateSync } from 'node:zlib';

let _native = null;
try { _native = createRequire(import.meta.url)('./zopfli.node'); } catch { _native = null; }

// ============================================================================
// 1. CRC-32, Adler-32, PNG Codec (bit depth 8, colour types 0/2/3/4/6)
// ============================================================================

const PNG_SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CT_BPP = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}

function crc32(buf, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(buf) {
  let a = 1, b = 0;
  const len = buf.length;
  for (let i = 0; i < len; ) {
    const end = i + 5552 < len ? i + 5552 : len;
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

let _decRgba = null;
let _decSamples = null;
let _fileBuf = null;

function readFileReuse(p) {
  const fd = openSync(p, 'r');
  try {
    const sz = fstatSync(fd).size;
    if (_fileBuf === null || _fileBuf.length < sz) _fileBuf = Buffer.allocUnsafe(sz);
    let off = 0;
    while (off < sz) {
      const n = readSync(fd, _fileBuf, off, sz - off, off);
      if (n <= 0) break;
      off += n;
    }
    return _fileBuf.subarray(0, sz);
  } finally {
    closeSync(fd);
  }
}

function decodePng(bytes) {
  for (let i = 0; i < 8; i++) {
    if (bytes[i] !== PNG_SIG[i]) throw new Error('Invalid PNG signature');
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, colourType = 0;
  let palette = null, trns = null;
  const idatParts = [];

  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) {
      throw new Error(`CRC mismatch in ${type}`);
    }
    at += 12 + len;

    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      if (data[8] !== 8 || data[10] !== 0 || data[11] !== 0 || data[12] !== 0) {
        throw new Error('Unsupported IHDR');
      }
      colourType = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idatParts.push(data);
    else if (type === 'IEND') break;
  }

  const bpp = CT_BPP[colourType];
  const stride = width * bpp;
  const idatBuf = idatParts.length === 1 ? idatParts[0] : Buffer.concat(idatParts);
  const rawLen = height * (stride + 1);
  let raw = null;
  if (idatBuf.length >= 6 && (idatBuf[0] & 0x0f) === 8 && (idatBuf[1] & 0x20) === 0) {
    ensureScratchRaw(rawLen);
    let p = 2, outP = 0, ok = true, fin = 0;
    while (!fin) {
      if (p + 5 > idatBuf.length) { ok = false; break; }
      const hdr = idatBuf[p++];
      fin = hdr & 1;
      if (((hdr >>> 1) & 3) !== 0) { ok = false; break; }
      const blen = idatBuf[p] | (idatBuf[p + 1] << 8);
      const nlen = idatBuf[p + 2] | (idatBuf[p + 3] << 8);
      p += 4;
      if (((blen ^ 0xffff) & 0xffff) !== nlen || p + blen > idatBuf.length || outP + blen > rawLen) { ok = false; break; }
      _scrRawA.set(idatBuf.subarray(p, p + blen), outP);
      p += blen; outP += blen;
    }
    if (ok && outP === rawLen) raw = _scrRawA.subarray(0, rawLen);
  }
  if (raw === null) raw = inflateSync(idatBuf);
  const n = width * height;
  const rgbaLen = n * 4;
  if (_decRgba === null || _decRgba.length < rgbaLen) _decRgba = new Uint8Array(rgbaLen);
  const rgba = _decRgba.subarray(0, rgbaLen);
  let samples;
  if (colourType === 6) {
    samples = rgba;
  } else {
    const sLen = height * stride;
    if (_decSamples === null || _decSamples.length < sLen) _decSamples = new Uint8Array(sLen);
    samples = _decSamples.subarray(0, sLen);
  }

  for (let y = 0; y < height; y++) {
    const src = y * (stride + 1);
    const ft = raw[src];
    const r0 = src + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(r0, r0 + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < bpp; i++) samples[o + i] = raw[r0 + i];
      for (let i = bpp; i < stride; i++) samples[o + i] = raw[r0 + i] + samples[o + i - bpp];
    } else if (ft === 2) {
      if (y === 0) samples.set(raw.subarray(r0, r0 + stride), o);
      else for (let i = 0; i < stride; i++) samples[o + i] = raw[r0 + i] + samples[p + i];
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        samples[o + i] = raw[r0 + i] + ((a + b) >> 1);
      }
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[r0 + i] + paeth(a, b, c);
      }
    } else {
      throw new Error(`Invalid filter ${ft}`);
    }
  }

  if (colourType === 6) {
    // samples already points into rgba
  } else if (colourType === 2) {
    const key = trns === null ? -1 : ((trns[1] << 16) | (trns[3] << 8) | trns[5]);
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      const r = samples[s], g = samples[s + 1], b = samples[s + 2];
      rgba[d] = r; rgba[d + 1] = g; rgba[d + 2] = b;
      rgba[d + 3] = ((r << 16) | (g << 8) | b) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
      rgba[d + 3] = samples[s + 1];
    }
  } else if (colourType === 3) {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i] * 4;
      rgba[d] = lut[e]; rgba[d + 1] = lut[e + 1]; rgba[d + 2] = lut[e + 2]; rgba[d + 3] = lut[e + 3];
    }
  }
  return { width, height, rgba };
}

function encodePng(width, height, colourType, plte, trns, idat) {
  const ihdr = new Uint8Array(13);
  const iv = new DataView(ihdr.buffer);
  iv.setUint32(0, width);
  iv.setUint32(4, height);
  ihdr[8] = 8;
  ihdr[9] = colourType;

  const chunks = [['IHDR', ihdr]];
  if (plte !== null) chunks.push(['PLTE', plte]);
  if (trns !== null) chunks.push(['tRNS', trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);

  let total = 8;
  for (let i = 0; i < chunks.length; i++) total += 12 + chunks[i][1].length;
  const out = new Uint8Array(total);
  const ov = new DataView(out.buffer);
  out.set(PNG_SIG, 0);
  let at = 8;
  for (let i = 0; i < chunks.length; i++) {
    const name = chunks[i][0], data = chunks[i][1];
    ov.setUint32(at, data.length);
    out[at + 4] = name.charCodeAt(0);
    out[at + 5] = name.charCodeAt(1);
    out[at + 6] = name.charCodeAt(2);
    out[at + 7] = name.charCodeAt(3);
    out.set(data, at + 8);
    ov.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

// ============================================================================
// 2. Pure-JS Optimal-Parse DEFLATE Engine
// ============================================================================

const LEN_BASE = Int32Array.from([
  3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258,
]);
const LEN_EXTRA = Uint8Array.from([
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
]);
const DIST_BASE = Int32Array.from([
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
]);
const DIST_EXTRA = Uint8Array.from([
  0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
]);
const CL_ORDER = Uint8Array.from([
  16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
]);
const BUCKET_TOPS = Int32Array.from([16, 18, 22, 26, 30, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 257]);
const NUM_BTOPS = BUCKET_TOPS.length;

const LEN_TO_SYM = new Uint16Array(259);
const LEN_TO_EXTRA = new Uint8Array(259);
const LEN_TO_EVAL = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const base = LEN_BASE[s], eb = LEN_EXTRA[s], nb = s < 28 ? LEN_BASE[s + 1] : 259;
  for (let l = base; l < nb; l++) { LEN_TO_SYM[l] = 257 + s; LEN_TO_EXTRA[l] = eb; LEN_TO_EVAL[l] = l - base; }
}
LEN_TO_SYM[258] = 285; LEN_TO_EXTRA[258] = 0; LEN_TO_EVAL[258] = 0;

const DIST_TO_SYM = new Uint8Array(32769);
const DIST_TO_EXTRA = new Uint8Array(32769);
const DIST_TO_EVAL = new Uint16Array(32769);
for (let s = 0; s < 30; s++) {
  const base = DIST_BASE[s], eb = DIST_EXTRA[s], nb = s < 29 ? DIST_BASE[s + 1] : 32769;
  for (let d = base; d < nb; d++) { DIST_TO_SYM[d] = s; DIST_TO_EXTRA[d] = eb; DIST_TO_EVAL[d] = d - base; }
}

const FIXED_LL_LENS = new Uint8Array(288);
for (let i = 0; i <= 143; i++) FIXED_LL_LENS[i] = 8;
for (let i = 144; i <= 255; i++) FIXED_LL_LENS[i] = 9;
for (let i = 256; i <= 279; i++) FIXED_LL_LENS[i] = 7;
for (let i = 280; i <= 287; i++) FIXED_LL_LENS[i] = 8;
const FIXED_D_LENS = new Uint8Array(32).fill(5);

const REV15 = new Uint16Array(32768);
for (let i = 0; i < 32768; i++) {
  let x = i, r = 0;
  for (let b = 0; b < 15; b++) { r = (r << 1) | (x & 1); x >>>= 1; }
  REV15[i] = r;
}

function buildCanonicalCodes(lens, count, outCodes) {
  const blCount = new Int32Array(16);
  for (let i = 0; i < count; i++) { const l = lens[i]; if (l > 0) blCount[l]++; }
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  for (let i = 0; i < count; i++) {
    const l = lens[i];
    outCodes[i] = l > 0 ? (REV15[nextCode[l]++] >>> (15 - l)) : 0;
  }
}

const FIXED_LL_CODES = new Uint16Array(288);
const FIXED_D_CODES = new Uint16Array(32);
buildCanonicalCodes(FIXED_LL_LENS, 288, FIXED_LL_CODES);
buildCanonicalCodes(FIXED_D_LENS, 32, FIXED_D_CODES);

// Exact Package-Merge Length-Limited Huffman
const PM_MAX_N = 288;
const PM_STRIDE = PM_MAX_N * 2;
const pmLeafSym = new Int32Array(PM_MAX_N);
const pmLeafFreq = new Float64Array(PM_MAX_N);
const pmCurW = new Float64Array(PM_STRIDE);
const pmNextW = new Float64Array(PM_STRIDE);
const pmPkgW = new Float64Array(PM_MAX_N);
const pmLeafCountAt = new Uint16Array(16 * PM_STRIDE);

const EMPTY_U16 = new Uint16Array(0);

function buildLengthLimitedHuffman(freqs, n, maxBits, outLens) {
  outLens.fill(0, 0, n);
  let m = 0;
  for (let i = 0; i < n; i++) {
    const f = freqs[i];
    if (f > 0) { pmLeafSym[m] = i; pmLeafFreq[m] = f; m++; }
  }
  if (m === 0) return;
  if (m === 1) { outLens[pmLeafSym[0]] = 1; return; }
  if (m === 2) { outLens[pmLeafSym[0]] = 1; outLens[pmLeafSym[1]] = 1; return; }

  for (let i = 1; i < m; i++) {
    const f = pmLeafFreq[i], s = pmLeafSym[i];
    let j = i - 1;
    while (j >= 0 && (pmLeafFreq[j] > f || (pmLeafFreq[j] === f && pmLeafSym[j] > s))) {
      pmLeafFreq[j + 1] = pmLeafFreq[j]; pmLeafSym[j + 1] = pmLeafSym[j]; j--;
    }
    pmLeafFreq[j + 1] = f; pmLeafSym[j + 1] = s;
  }

  for (let i = 0; i < m; i++) { pmCurW[i] = pmLeafFreq[i]; pmLeafCountAt[i + 1] = i + 1; }
  let curLen = m;
  const limit = 2 * m - 2;
  for (let d = 1; d < maxBits; d++) {
    const numPkg = curLen >>> 1;
    for (let p = 0; p < numPkg; p++) pmPkgW[p] = pmCurW[p * 2] + pmCurW[p * 2 + 1];
    const base = d * PM_STRIDE;
    pmLeafCountAt[base] = 0;
    let li = 0, pi = 0, outIdx = 0;
    while (outIdx < limit && (li < m || pi < numPkg)) {
      if (pi >= numPkg || (li < m && pmLeafFreq[li] <= pmPkgW[pi])) pmNextW[outIdx] = pmLeafFreq[li++];
      else pmNextW[outIdx] = pmPkgW[pi++];
      outIdx++;
      pmLeafCountAt[base + outIdx] = li;
    }
    for (let i = 0; i < outIdx; i++) pmCurW[i] = pmNextW[i];
    curLen = outIdx;
  }

  let k = limit;
  for (let d = maxBits - 1; d >= 0; d--) {
    const numLeaves = d === 0 ? k : pmLeafCountAt[d * PM_STRIDE + k];
    for (let j = 0; j < numLeaves; j++) outLens[pmLeafSym[j]] = (outLens[pmLeafSym[j]] + 1) | 0;
    k = (k - numLeaves) << 1;
    if (k === 0) break;
  }
}

const clTmpComb = new Uint8Array(320);
const clTmpRle = new Uint8Array(320);
const clTmpExtra = new Uint8Array(320);
const clTmpFreq = new Int32Array(19);
const clTmpLens = new Uint8Array(19);
const clBestRle = new Uint8Array(320);
const clBestExtra = new Uint8Array(320);
const clBestLens = new Uint8Array(19);

function encodeRleSeq(comb, len, use16, useZero, outRle, outExtra, outFreq) {
  outFreq.fill(0);
  let n = 0, i = 0;
  while (i < len) {
    const v = comb[i];
    let run = 1;
    while (i + run < len && comb[i + run] === v) run++;
    if (v === 0 && useZero && run >= 3) {
      let rem = run;
      while (rem >= 3) {
        if (rem >= 11) {
          let take = rem > 138 ? 138 : rem;
          if (rem - take > 0 && rem - take < 3) take = rem - 3;
          outRle[n] = 18; outExtra[n] = take - 11; outFreq[18]++; n++; rem -= take;
        } else {
          outRle[n] = 17; outExtra[n] = rem - 3; outFreq[17]++; n++; rem = 0;
        }
      }
      while (rem-- > 0) { outRle[n] = 0; outExtra[n] = 0; outFreq[0]++; n++; }
    } else if (v !== 0 && use16 && run >= 4) {
      outRle[n] = v; outExtra[n] = 0; outFreq[v]++; n++;
      let rem = run - 1;
      while (rem >= 3) {
        let take = rem > 6 ? 6 : rem;
        if (rem - take > 0 && rem - take < 3) take = rem - 3;
        outRle[n] = 16; outExtra[n] = take - 3; outFreq[16]++; n++; rem -= take;
      }
      while (rem-- > 0) { outRle[n] = v; outExtra[n] = 0; outFreq[v]++; n++; }
    } else {
      for (let k = 0; k < run; k++) { outRle[n] = v; outExtra[n] = 0; outFreq[v]++; n++; }
    }
    i += run;
  }
  return n;
}

function calcDynamicHeader(llLens, dLens, saveBest) {
  let hlit = 286;
  while (hlit > 257 && llLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && dLens[hdist - 1] === 0) hdist--;
  const combLen = hlit + hdist;
  for (let i = 0; i < hlit; i++) clTmpComb[i] = llLens[i];
  for (let i = 0; i < hdist; i++) clTmpComb[hlit + i] = dLens[i];

  let bestBits = 1e18, bestHclen = 4, bestRleLen = 0;
  for (let mode = 0; mode < 4; mode++) {
    const rleLen = encodeRleSeq(clTmpComb, combLen, (mode & 1) !== 0, (mode & 2) !== 0, clTmpRle, clTmpExtra, clTmpFreq);
    buildLengthLimitedHuffman(clTmpFreq, 19, 7, clTmpLens);
    let hclen = 19;
    while (hclen > 4 && clTmpLens[CL_ORDER[hclen - 1]] === 0) hclen--;
    let bits = 14 + 3 * hclen;
    for (let s = 0; s < 19; s++) {
      const f = clTmpFreq[s];
      if (f > 0) {
        bits += f * clTmpLens[s];
        if (s === 16) bits += f * 2;
        else if (s === 17) bits += f * 3;
        else if (s === 18) bits += f * 7;
      }
    }
    if (bits < bestBits) {
      bestBits = bits; bestHclen = hclen; bestRleLen = rleLen;
      if (saveBest) {
        clBestLens.set(clTmpLens);
        clBestRle.set(clTmpRle.subarray(0, rleLen));
        clBestExtra.set(clTmpExtra.subarray(0, rleLen));
      }
    }
  }
  return { bits: bestBits, hlit, hdist, hclen: bestHclen, rleLen: bestRleLen };
}

function optimizeCountsForRle(counts, length, outCounts, relShift = 0) {
  for (let i = 0; i < length; i++) outCounts[i] = counts[i];
  let len = length;
  while (len > 0 && outCounts[len - 1] === 0) len--;
  if (len === 0) return;
  const good = new Uint8Array(len);
  let symbol = outCounts[0], stride = 0;
  for (let i = 0; i < len + 1; i++) {
    if (i === len || outCounts[i] !== symbol) {
      if ((symbol === 0 && stride >= 5) || (symbol !== 0 && stride >= 7)) {
        for (let k = 0; k < stride; k++) good[i - k - 1] = 1;
      }
      stride = 1; if (i !== len) symbol = outCounts[i];
    } else stride++;
  }
  stride = 0; let limit = outCounts[0], sum = 0;
  for (let i = 0; i < len + 1; i++) {
    const tol = relShift > 0 ? Math.max(4, limit >>> relShift) : 4;
    if (i === len || good[i] || Math.abs(outCounts[i] - limit) >= tol) {
      if (stride >= 4 || (stride >= 3 && sum === 0)) {
        let count = Math.floor((sum + (stride >> 1)) / stride);
        if (count < 1) count = 1;
        if (sum === 0) count = 0;
        for (let k = 0; k < stride; k++) outCounts[i - k - 1] = count;
      }
      stride = 0; sum = 0;
      if (i < len - 3) limit = Math.floor((outCounts[i] + outCounts[i + 1] + outCounts[i + 2] + outCounts[i + 3] + 2) / 4);
      else if (i < len) limit = outCounts[i];
      else limit = 0;
    }
    stride++;
    if (i !== len) { sum += outCounts[i]; if (stride >= 4) limit = Math.floor((sum + (stride >> 1)) / stride); }
  }
}

const optLLFreq = new Int32Array(286);
const optDFreq = new Int32Array(30);
const tmpLLLens = new Uint8Array(286);
const tmpDLens = new Uint8Array(30);
const tmpLLLens2 = new Uint8Array(286);
const tmpDLens2 = new Uint8Array(30);

function calcBlockDynamicBits(llFreq, dFreq, extraBits, outLLLens, outDLens, tryRleOpt = true) {
  buildLengthLimitedHuffman(llFreq, 286, 15, tmpLLLens);
  buildLengthLimitedHuffman(dFreq, 30, 15, tmpDLens);
  let dataBits1 = extraBits;
  let llBits1 = 0;
  let dBitsRaw = 0;
  for (let i = 0; i < 286; i++) if (llFreq[i] > 0) { const b1 = llFreq[i] * tmpLLLens[i]; llBits1 += b1; dataBits1 += b1; }
  for (let i = 0; i < 30; i++) if (dFreq[i] > 0) { const db = dFreq[i] * tmpDLens[i]; dBitsRaw += db; dataBits1 += db; }
  let bestTotal = 3 + calcDynamicHeader(tmpLLLens, tmpDLens, false).bits + dataBits1;
  if (outLLLens) outLLLens.set(tmpLLLens);
  if (outDLens) outDLens.set(tmpDLens);

  if (!tryRleOpt) return bestTotal;

  optimizeCountsForRle(dFreq, 30, optDFreq, 0);
  buildLengthLimitedHuffman(optDFreq, 30, 15, tmpDLens2);
  let dBits2 = 0, validD2 = true;
  for (let i = 0; i < 30; i++) {
    if (dFreq[i] > 0) { if (tmpDLens2[i] === 0) { validD2 = false; break; } dBits2 += dFreq[i] * tmpDLens2[i]; }
  }
  if (validD2) {
    const totalRawLLOptD = 3 + calcDynamicHeader(tmpLLLens, tmpDLens2, false).bits + extraBits + llBits1 + dBits2;
    if (totalRawLLOptD < bestTotal) {
      bestTotal = totalRawLLOptD;
      if (outLLLens) outLLLens.set(tmpLLLens);
      if (outDLens) outDLens.set(tmpDLens2);
    }
  }

  optimizeCountsForRle(llFreq, 286, optLLFreq, 0);
  buildLengthLimitedHuffman(optLLFreq, 286, 15, tmpLLLens2);
  let llBits2 = 0, validLL2 = true;
  for (let i = 0; i < 286; i++) {
    if (llFreq[i] > 0) { if (tmpLLLens2[i] === 0) { validLL2 = false; break; } llBits2 += llFreq[i] * tmpLLLens2[i]; }
  }
  if (validLL2) {
    const totalMix = 3 + calcDynamicHeader(tmpLLLens2, tmpDLens, false).bits + extraBits + llBits2 + dBitsRaw;
    if (totalMix < bestTotal) {
      bestTotal = totalMix;
      if (outLLLens) outLLLens.set(tmpLLLens2);
      if (outDLens) outDLens.set(tmpDLens);
    }
    if (validD2) {
      const totalBoth = 3 + calcDynamicHeader(tmpLLLens2, tmpDLens2, false).bits + extraBits + llBits2 + dBits2;
      if (totalBoth < bestTotal) {
        bestTotal = totalBoth;
        if (outLLLens) outLLLens.set(tmpLLLens2);
        if (outDLens) outDLens.set(tmpDLens2);
      }
    }
  }

  // Relative-tolerance RLE smoothing for large-count blocks
  optimizeCountsForRle(llFreq, 286, optLLFreq, 3);
  buildLengthLimitedHuffman(optLLFreq, 286, 15, tmpLLLens2);
  let llBits3 = 0, validLL3 = true;
  for (let i = 0; i < 286; i++) {
    if (llFreq[i] > 0) { if (tmpLLLens2[i] === 0) { validLL3 = false; break; } llBits3 += llFreq[i] * tmpLLLens2[i]; }
  }
  if (validLL3) {
    const t3a = 3 + calcDynamicHeader(tmpLLLens2, tmpDLens, false).bits + extraBits + llBits3 + dBitsRaw;
    if (t3a < bestTotal) { bestTotal = t3a; if (outLLLens) outLLLens.set(tmpLLLens2); if (outDLens) outDLens.set(tmpDLens); }
    if (validD2) {
      const t3b = 3 + calcDynamicHeader(tmpLLLens2, tmpDLens2, false).bits + extraBits + llBits3 + dBits2;
      if (t3b < bestTotal) { bestTotal = t3b; if (outLLLens) outLLLens.set(tmpLLLens2); if (outDLens) outDLens.set(tmpDLens2); }
    }
  }
  return bestTotal;
}

function calcBlockFixedBits(llFreq, dFreq, extraBits) {
  let bits = 3 + extraBits;
  for (let i = 0; i < 286; i++) if (llFreq[i] > 0) bits += llFreq[i] * FIXED_LL_LENS[i];
  for (let i = 0; i < 30; i++) if (dFreq[i] > 0) bits += dFreq[i] * 5;
  return bits;
}

function evalHistBits(llFreq, dFreq, extraBits) {
  llFreq[256] = 1;
  const dyn = calcBlockDynamicBits(llFreq, dFreq, extraBits, null, null, false);
  const fix = calcBlockFixedBits(llFreq, dFreq, extraBits);
  return dyn < fix ? dyn : fix;
}

const H3_BITS = 15, H3_SIZE = 1 << H3_BITS, H3_MASK = H3_SIZE - 1;
const H4_BITS = 16, H4_SIZE = 1 << H4_BITS, H4_MASK = H4_SIZE - 1;
const WIN_SIZE = 32768, WIN_MASK = WIN_SIZE - 1;

function hash3(b0, b1, b2) {
  return (Math.imul((b0 << 10) ^ (b1 << 5) ^ b2, 0x9e3779b1) >>> (32 - H3_BITS)) & H3_MASK;
}
function hash4(b0, b1, b2, b3) {
  return (Math.imul((b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)), 0x1e35a7bd) >>> (32 - H4_BITS)) & H4_MASK;
}
function hash6(b0, b1, b2, b3, b4, b5) {
  const v1 = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
  const v2 = b4 | (b5 << 8);
  return (Math.imul(v1 ^ Math.imul(v2, 0x9e3779b1), 0x1e35a7bd) >>> (32 - H4_BITS)) & H4_MASK;
}

let _runCap = 0, _runSame = null, _runSameBpp = null, _runSameRow = null;
function computeRuns(data, start, end, bpp, rowBytes) {
  const len = end - start;
  if (len > _runCap) {
    _runCap = len;
    _runSame = new Uint16Array(len);
    _runSameBpp = new Uint16Array(len);
    _runSameRow = new Uint16Array(len);
  }
  const same = _runSame;
  let r = 0;
  for (let i = len - 1; i >= 0; i--) {
    const p = start + i;
    if (i + 1 < len && data[p] === data[p + 1]) r = r < 520 ? r + 1 : 520;
    else r = 1;
    same[i] = r;
  }
  let sameBpp = EMPTY_U16;
  const hasSameBpp = bpp > 1;
  if (hasSameBpp) {
    sameBpp = _runSameBpp;
    let rb = 0;
    for (let i = len - 1; i >= 0; i--) {
      const p = start + i;
      if (p >= bpp && data[p] === data[p - bpp]) rb = rb < 520 ? rb + 1 : 520;
      else rb = 0;
      sameBpp[i] = rb;
    }
  }
  let sameRow = EMPTY_U16;
  const hasSameRow = rowBytes > bpp && rowBytes <= WIN_SIZE;
  if (hasSameRow) {
    sameRow = _runSameRow;
    let rr = 0;
    for (let i = len - 1; i >= 0; i--) {
      const p = start + i;
      if (p >= rowBytes && data[p] === data[p - rowBytes]) rr = rr < 520 ? rr + 1 : 520;
      else rr = 0;
      sameRow[i] = rr;
    }
  }
  return { same, sameBpp, hasSameBpp, sameRow, hasSameRow };
}

const _lzHead = new Int32Array(H3_SIZE);
const _lzPrev = new Int32Array(WIN_SIZE);
let _lzSymCap = 0, _lzSymLL = null, _lzSymD = null, _lzSymPos = null;

function fastLazyLZ77(data, bpp, maxChain = 48) {
  const n = data.length;
  const head = _lzHead; head.fill(-1);
  const prev = _lzPrev; prev.fill(-1);
  const needCap = Math.max(4096, n >>> 2);
  if (_lzSymCap < needCap) {
    _lzSymCap = needCap;
    _lzSymLL = new Uint16Array(_lzSymCap);
    _lzSymD = new Uint16Array(_lzSymCap);
    _lzSymPos = new Int32Array(_lzSymCap);
  }
  let cap = _lzSymCap;
  let symLitLen = _lzSymLL;
  let symDist = _lzSymD;
  let symPos = _lzSymPos;
  let numSyms = 0;
  function grow() {
    cap = Math.min(n + 64, Math.max(cap + (cap >>> 1), cap + 65536));
    const nl = new Uint16Array(cap); nl.set(symLitLen.subarray(0, numSyms)); symLitLen = _lzSymLL = nl;
    const nd = new Uint16Array(cap); nd.set(symDist.subarray(0, numSyms)); symDist = _lzSymD = nd;
    const np = new Int32Array(cap); np.set(symPos.subarray(0, numSyms)); symPos = _lzSymPos = np;
    _lzSymCap = cap;
  }
  let bestL = 0, bestD = 0;
  function findBest(pos) {
    bestL = 0; bestD = 0;
    const maxLen = n - pos < 258 ? n - pos : 258;
    if (maxLen < 3) return;
    const b0 = data[pos], b1 = data[pos + 1], b2 = data[pos + 2];
    let bl = 2, bd = 0;
    if (pos >= 1 && data[pos - 1] === b0 && data[pos] === b1 && data[pos + 1] === b2) {
      let l = 3; while (l < maxLen && data[pos + l] === b0) l++;
      bl = l; bd = 1;
      if (bl === maxLen) { bestL = bl; bestD = bd; return; }
    }
    if (bpp > 1 && pos >= bpp && data[pos - bpp] === b0 && data[pos - bpp + 1] === b1 && data[pos - bpp + 2] === b2) {
      let l = 3; while (l < maxLen && data[pos + l] === data[pos + l - bpp]) l++;
      if (l > bl) { bl = l; bd = bpp; if (bl === maxLen) { bestL = bl; bestD = bd; return; } }
    }
    const minPos = pos > WIN_SIZE ? pos - WIN_SIZE : 0;
    const h = hash3(b0, b1, b2);
    let p = head[h], chain = maxChain;
    let scanEnd = data[pos + bl], scanEndM1 = data[pos + bl - 1];
    while (p >= minPos && chain-- > 0) {
      if (data[p + bl] === scanEnd && data[p + bl - 1] === scanEndM1 &&
          data[p] === b0 && data[p + 1] === b1 && data[p + 2] === b2) {
        let l = 3; while (l < maxLen && data[p + l] === data[pos + l]) l++;
        if (l > bl) {
          bl = l; bd = pos - p;
          if (bl === maxLen) break;
          scanEnd = data[pos + bl]; scanEndM1 = data[pos + bl - 1];
        }
      }
      const next = prev[p & WIN_MASK];
      if (next >= p) break;
      p = next;
    }
    if (bl >= 3) { bestL = bl; bestD = bd; }
  }
  let pos = 0;
  while (pos < n) {
    if (numSyms >= cap) grow();
    if (pos + 2 < n) {
      findBest(pos);
      const len1 = bestL, dist1 = bestD;
      const h0 = hash3(data[pos], data[pos + 1], data[pos + 2]);
      prev[pos & WIN_MASK] = head[h0]; head[h0] = pos;
      if (len1 >= 3) {
        if (len1 < 64 && pos + 3 < n) {
          findBest(pos + 1);
          if (bestL > len1 + 1) {
            symLitLen[numSyms] = data[pos]; symDist[numSyms] = 0; symPos[numSyms] = pos;
            numSyms++; pos++; continue;
          }
        }
        symLitLen[numSyms] = 256 + len1; symDist[numSyms] = dist1; symPos[numSyms] = pos;
        numSyms++;
        const endInsert = pos + len1 < n - 2 ? pos + len1 : n - 2;
        const kStart = (dist1 <= bpp && len1 >= 64 && endInsert - 4 > pos + 1) ? endInsert - 4 : pos + 1;
        for (let k = kStart; k < endInsert; k++) {
          const hk = hash3(data[k], data[k + 1], data[k + 2]);
          prev[k & WIN_MASK] = head[hk]; head[hk] = k;
        }
        pos += len1; continue;
      }
    }
    symLitLen[numSyms] = data[pos]; symDist[numSyms] = 0; symPos[numSyms] = pos;
    numSyms++; pos++;
  }
  return { symLitLen, symDist, symPos, numSyms };
}

const spLeftLL = new Int32Array(286);
const spLeftD = new Int32Array(30);
const spRightLL = new Int32Array(286);
const spRightD = new Int32Array(30);
const spBaseLL = new Int32Array(286);
const spBaseD = new Int32Array(30);

function estimateLZ77RangeBits(symLitLen, symDist, l, r) {
  spLeftLL.fill(0); spLeftD.fill(0);
  let extra = 0;
  for (let i = l; i < r; i++) {
    const v = symLitLen[i];
    if (v < 256) spLeftLL[v]++;
    else {
      const len = v - 256, dist = symDist[i];
      spLeftLL[LEN_TO_SYM[len]]++;
      spLeftD[DIST_TO_SYM[dist]]++;
      extra += LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
    }
  }
  return evalHistBits(spLeftLL, spLeftD, extra);
}

function findBestSplitPoint(symLitLen, symDist, l, r, candSeeds = null) {
  spBaseLL.fill(0); spBaseD.fill(0);
  let totalExtra = 0;
  for (let i = l; i < r; i++) {
    const v = symLitLen[i];
    if (v < 256) spBaseLL[v]++;
    else {
      const len = v - 256, dist = symDist[i];
      spBaseLL[LEN_TO_SYM[len]]++;
      spBaseD[DIST_TO_SYM[dist]]++;
      totalExtra += LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
    }
  }
  const wholeCost = evalHistBits(spBaseLL, spBaseD, totalExtra);
  spBaseLL[256] = 0;

  const loLL = new Int32Array(286);
  const loD = new Int32Array(30);
  let loExtra = 0;
  let lo = l, hi = r;
  let bestPos = l, bestCost = 1e18;
  const NUM = 9;
  const pts = new Int32Array(NUM);

  while (hi - lo > NUM) {
    spLeftLL.set(loLL);
    spLeftD.set(loD);
    let leftExtra = loExtra;
    for (let s = 0; s < 286; s++) spRightLL[s] = spBaseLL[s] - loLL[s];
    for (let s = 0; s < 30; s++) spRightD[s] = spBaseD[s] - loD[s];
    let rightExtra = totalExtra - loExtra;

    let cursor = lo;
    let minIdx = 0, minVal = 1e18;
    for (let i = 0; i < NUM; i++) {
      const p = lo + Math.floor(((i + 1) * (hi - lo)) / (NUM + 1));
      pts[i] = p;
      while (cursor < p) {
        const v = symLitLen[cursor];
        if (v < 256) { spLeftLL[v]++; spRightLL[v]--; }
        else {
          const len = v - 256, dist = symDist[cursor];
          const ls = LEN_TO_SYM[len], ds = DIST_TO_SYM[dist];
          const eb = LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
          spLeftLL[ls]++; spRightLL[ls]--;
          spLeftD[ds]++; spRightD[ds]--;
          leftExtra += eb; rightExtra -= eb;
        }
        cursor++;
      }
      const c = evalHistBits(spLeftLL, spLeftD, leftExtra) + evalHistBits(spRightLL, spRightD, rightExtra);
      spLeftLL[256] = 0; spRightLL[256] = 0;
      if (c < minVal) { minVal = c; minIdx = i; }
      if (c < bestCost) { bestCost = c; bestPos = p; }
    }
    const newLo = minIdx === 0 ? lo : pts[minIdx - 1];
    const newHi = minIdx === NUM - 1 ? hi : pts[minIdx + 1];
    for (let k = lo; k < newLo; k++) {
      const v = symLitLen[k];
      if (v < 256) loLL[v]++;
      else {
        const len = v - 256, dist = symDist[k];
        loLL[LEN_TO_SYM[len]]++; loD[DIST_TO_SYM[dist]]++;
        loExtra += LEN_TO_EXTRA[len] + DIST_TO_EXTRA[dist];
      }
    }
    lo = newLo; hi = newHi;
  }
  if (candSeeds !== null && candSeeds.length > 0) {
    for (let si = 0; si < candSeeds.length; si++) {
      const p = candSeeds[si];
      if (p <= l + 40 || p >= r - 40) continue;
      const c = estimateLZ77RangeBits(symLitLen, symDist, l, p) + estimateLZ77RangeBits(symLitLen, symDist, p, r);
      if (c < bestCost) { bestCost = c; bestPos = p; }
    }
  }
  return { pos: bestPos, cost: bestCost, wholeCost };
}

function splitLZ77Blocks(symLitLen, symDist, numSyms, maxBlocks = 28, initialSplits = null, candSeeds = null) {
  if (numSyms < 160) return [0, numSyms];
  const splits = initialSplits !== null ? initialSplits.slice() : [0, numSyms];
  const done = new Set();
  const cache = new Map();
  // Evaluate an interval once: gain = wholeCost - bestSplitCost (-1 when the split fails the accept test).
  function evalInterval(l, r) {
    const { pos, cost, wholeCost } = findBestSplitPoint(symLitLen, symDist, l, r, candSeeds);
    const gain = wholeCost - cost;
    if (cost < wholeCost - 20 && pos > l + 40 && pos < r - 40) return { pos, gain };
    return { pos, gain: -1 };
  }
  while (splits.length - 1 < maxBlocks) {
    let bestIdx = -1, bestGain = -Infinity;
    for (let i = 0; i < splits.length - 1; i++) {
      const l = splits[i], r = splits[i + 1];
      if (done.has(l) || r - l < 160) continue;
      let c = cache.get(l);
      if (c === undefined) { c = evalInterval(l, r); cache.set(l, c); }
      if (c.gain < 0) { done.add(l); cache.delete(l); continue; }
      if (c.gain > bestGain) { bestGain = c.gain; bestIdx = i; }
    }
    if (bestIdx === -1) break;
    const l = splits[bestIdx];
    const c = cache.get(l);
    splits.splice(bestIdx + 1, 0, c.pos);
    cache.delete(l);
  }
  return splits;
}

let _mcBCap = 0, _mcOff = null, _mcRun258 = null, _mcReach = null, _mcPeaks = null, _mcNextPeak = null;
let _mcMCap = 0, _mcLen = null, _mcDist = null, _mcDSym = null;

function buildBlockMatchCache(data, bStart, bEnd, bpp, rowBytes, maxChain, st, useH6 = false) {
  const B = bEnd - bStart;
  const { same, sameBpp, hasSameBpp, sameRow, hasSameRow } = computeRuns(data, bStart, bEnd, bpp, rowBytes);
  const { head3, prev3, head4, prev4, head2, prev2, headB, prevB, head6, prev6 } = st;
  const bppSym = DIST_TO_SYM[bpp];
  const rowSym = rowBytes <= WIN_SIZE ? DIST_TO_SYM[rowBytes] : 29;
  const h3Win = 32768;

  if (B > _mcBCap) {
    _mcBCap = B;
    _mcOff = new Int32Array(B + 1);
    _mcRun258 = new Uint16Array(B);
    _mcReach = new Int32Array(B);
    _mcPeaks = new Int32Array(B + 1);
    _mcNextPeak = new Int32Array(B + 1);
  }
  const matchOff = _mcOff;
  let cap = _mcMCap;
  const needCap = Math.max(4096, B * 2);
  if (cap < needCap) {
    cap = needCap;
    _mcMCap = cap;
    _mcLen = new Uint16Array(cap);
    _mcDist = new Uint16Array(cap);
    _mcDSym = new Uint8Array(cap);
  }
  let matchLen = _mcLen;
  let matchDist = _mcDist;
  let matchDSym = _mcDSym;
  let mCount = 0;

  for (let i = 0; i < B; i++) {
    const posStart = mCount;
    matchOff[i] = posStart;
    const pos = bStart + i;
    const rem = bEnd - pos;
    const sHere = same[i];
    if (rem < 3) continue;

    if (mCount + 64 > cap) {
      while (cap < mCount + 64) cap <<= 1;
      const nl = new Uint16Array(cap); nl.set(matchLen.subarray(0, mCount)); matchLen = _mcLen = nl;
      const nd = new Uint16Array(cap); nd.set(matchDist.subarray(0, mCount)); matchDist = _mcDist = nd;
      const ns = new Uint8Array(cap); ns.set(matchDSym.subarray(0, mCount)); matchDSym = _mcDSym = ns;
      _mcMCap = cap;
    }

    if (pos > 0 && data[pos] === data[pos - 1] && sHere >= 258) {
      matchLen[mCount] = 258; matchDist[mCount] = 1; matchDSym[mCount] = 0; mCount++;
      if (sHere <= 262) {
        const b0 = data[pos], b1 = data[pos + 1], b2 = data[pos + 2];
        const h3 = hash3(b0, b1, b2);
        prev3[pos & WIN_MASK] = head3[h3]; head3[h3] = pos;
        if (rem >= 4) {
          const b3 = data[pos + 3];
          const h4 = hash4(b0, b1, b2, b3);
          prev4[pos & WIN_MASK] = head4[h4]; head4[h4] = pos;
          if (useH6 && rem >= 6) {
            const h6 = hash6(b0, b1, b2, b3, data[pos + 4], data[pos + 5]);
            prev6[pos & WIN_MASK] = head6[h6]; head6[h6] = pos;
          }
        }
        const h2 = (255 << 8) | b0;
        prev2[pos & WIN_MASK] = head2[h2]; head2[h2] = pos;
      }
      continue;
    }

    if (hasSameBpp && sameBpp[i] >= 258) {
      matchLen[mCount] = 258; matchDist[mCount] = bpp; matchDSym[mCount] = bppSym; mCount++;
      if (sameBpp[i] <= 262) {
        const b0 = data[pos], b1 = data[pos + 1], b2 = data[pos + 2];
        const h3 = hash3(b0, b1, b2);
        prev3[pos & WIN_MASK] = head3[h3]; head3[h3] = pos;
        if (rem >= 4) {
          const b3 = data[pos + 3];
          const h4 = hash4(b0, b1, b2, b3);
          prev4[pos & WIN_MASK] = head4[h4]; head4[h4] = pos;
          const hb = ((255 << 8) ^ ((b0 * 31 + b1 * 17 + b2 * 7 + b3) & 0xff)) & 0xffff;
          prevB[pos & WIN_MASK] = headB[hb]; headB[hb] = pos;
          if (useH6 && rem >= 6) {
            const h6 = hash6(b0, b1, b2, b3, data[pos + 4], data[pos + 5]);
            prev6[pos & WIN_MASK] = head6[h6]; head6[h6] = pos;
          }
        }
      }
      continue;
    }

    const maxLen = rem < 258 ? rem : 258;
    const b0 = data[pos], b1 = data[pos + 1], b2 = data[pos + 2];
    const rowL = hasSameRow ? (sameRow[i] < maxLen ? sameRow[i] : maxLen) : 0;

    let bestLen = 2;

    if (pos >= 1 && data[pos - 1] === b0 && data[pos] === b1 && data[pos + 1] === b2) {
      const l = sHere < maxLen ? sHere : maxLen;
      if (l >= 3) {
        bestLen = l;
        matchLen[mCount] = l; matchDist[mCount] = 1; matchDSym[mCount] = 0; mCount++;
      }
    }

    if (bestLen < maxLen && hasSameBpp && sameBpp[i] >= 3) {
      const l = sameBpp[i] < maxLen ? sameBpp[i] : maxLen;
      if (l > bestLen) {
        bestLen = l;
        if (mCount > posStart && matchDSym[mCount - 1] === bppSym) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = bpp; }
        else { matchLen[mCount] = l; matchDist[mCount] = bpp; matchDSym[mCount] = bppSym; mCount++; }
      }
    }

    if (bestLen < maxLen && hasSameBpp) {
      const d2 = bpp << 1;
      if (pos >= d2 && data[pos - d2] === b0 && data[pos - d2 + 1] === b1 && data[pos - d2 + 2] === b2) {
        let l = 3; while (l < maxLen && data[pos - d2 + l] === data[pos + l]) l++;
        if (l > bestLen) {
          bestLen = l; const ds = DIST_TO_SYM[d2];
          if (mCount > posStart && matchDSym[mCount - 1] === ds) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = d2; }
          else { matchLen[mCount] = l; matchDist[mCount] = d2; matchDSym[mCount] = ds; mCount++; }
        }
      }
    }

    const h3 = hash3(b0, b1, b2);
    const minPos = (rowL === maxLen && pos >= rowBytes) ? (pos - rowBytes) : (pos > WIN_SIZE ? pos - WIN_SIZE : 0);

    if (bestLen < 3) {
      const minPos3 = pos > h3Win ? (pos - h3Win > minPos ? pos - h3Win : minPos) : minPos;
      let p = head3[h3], steps3 = rowL === maxLen ? 8 : (maxChain < 24 ? maxChain : 24);
      while (p >= minPos3 && steps3-- > 0) {
        if (data[p] === b0 && data[p + 1] === b1 && data[p + 2] === b2) {
          let l = 3;
          while (l < maxLen && data[p + l] === data[pos + l]) l++;
          bestLen = l;
          const d = pos - p;
          const ds = DIST_TO_SYM[d];
          matchLen[mCount] = l; matchDist[mCount] = d; matchDSym[mCount] = ds; mCount++;
          break;
        }
        const next = prev3[p & WIN_MASK];
        if (next >= p) break;
        p = next;
      }
    }

    if (maxLen >= 4) {
      const b3 = data[pos + 3];
      const h4 = hash4(b0, b1, b2, b3);
      if (bestLen < maxLen) {
        let chainLimit = (rowL === maxLen) ? (maxChain < 16 ? maxChain : 16) : maxChain;
        let useH2 = false, useHB = false;
        let p = head4[h4];

        if (sHere >= 4 && sHere >= bestLen) {
          const sKey = sHere > 255 ? 255 : sHere;
          const h2 = (sKey << 8) | b0;
          if (head2[h2] >= minPos) {
            let steps1 = 12;
            let scanEnd = data[pos + bestLen], scanEndM1 = data[pos + bestLen - 1];
            while (p >= minPos && steps1-- > 0) {
              if (data[p + bestLen] === scanEnd && data[p + bestLen - 1] === scanEndM1 &&
                  data[p] === b0 && data[p + 1] === b1 && data[p + 2] === b2 && data[p + 3] === b3) {
                let l = 4;
                while (l < maxLen && data[p + l] === data[pos + l]) l++;
                if (l > bestLen) {
                  bestLen = l;
                  const d = pos - p;
                  const ds = DIST_TO_SYM[d];
                  if (mCount > posStart && matchDSym[mCount - 1] === ds) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = d; }
                  else { matchLen[mCount] = l; matchDist[mCount] = d; matchDSym[mCount] = ds; mCount++; }
                  if (bestLen === maxLen) break;
                  scanEnd = data[pos + bestLen]; scanEndM1 = data[pos + bestLen - 1];
                }
              }
              const next = prev4[p & WIN_MASK];
              if (next >= p) break;
              p = next;
            }
            p = head2[h2];
            useH2 = true;
          }
        }

        if (!useH2 && rowL < maxLen && bestLen < maxLen && hasSameBpp && sameBpp[i] >= bpp * 2 && sameBpp[i] >= bestLen) {
          const sbKey = sameBpp[i] > 255 ? 255 : sameBpp[i];
          const hb = ((sbKey << 8) ^ ((b0 * 31 + b1 * 17 + b2 * 7 + b3) & 0xff)) & 0xffff;
          if (headB[hb] >= minPos) {
            let stepsB = chainLimit > 20 ? 20 : (chainLimit >>> 2);
            let sEnd = data[pos + bestLen], sEndM1 = data[pos + bestLen - 1];
            while (p >= minPos && stepsB-- > 0) {
              if (data[p + bestLen] === sEnd && data[p + bestLen - 1] === sEndM1 &&
                  data[p] === b0 && data[p + 1] === b1 && data[p + 2] === b2 && data[p + 3] === b3) {
                let l = 4;
                while (l < maxLen && data[p + l] === data[pos + l]) l++;
                if (l > bestLen) {
                  bestLen = l;
                  const d = pos - p;
                  const ds = DIST_TO_SYM[d];
                  if (mCount > posStart && matchDSym[mCount - 1] === ds) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = d; }
                  else { matchLen[mCount] = l; matchDist[mCount] = d; matchDSym[mCount] = ds; mCount++; }
                  if (bestLen === maxLen) break;
                  sEnd = data[pos + bestLen]; sEndM1 = data[pos + bestLen - 1];
                }
              }
              const next = prev4[p & WIN_MASK];
              if (next >= p) break;
              p = next;
            }
            p = headB[hb];
            useHB = true;
          }
        }

        const doH6 = useH6 && maxLen >= 6 && !useH2 && !useHB && rowL < maxLen;
        if (bestLen < maxLen) {
          let chain = useHB && chainLimit > 96 ? ((chainLimit * 3) >>> 2)
            : (doH6 ? (bestLen >= 6 ? 0 : (chainLimit > 32 ? 32 : chainLimit)) : chainLimit);
          let scanEnd = data[pos + bestLen], scanEndM1 = data[pos + bestLen - 1];
          const chainArr = useH2 ? prev2 : (useHB ? prevB : prev4);
          const lStart = (useH2 && sHere <= 255) ? sHere : 4;
          while (p >= minPos && chain-- > 0) {
            if (data[p + bestLen] === scanEnd && data[p + bestLen - 1] === scanEndM1 &&
                data[p] === b0 && data[p + 1] === b1 && data[p + 2] === b2 && data[p + 3] === b3) {
              let l = lStart;
              while (l < maxLen && data[p + l] === data[pos + l]) l++;
              if (l > bestLen) {
                bestLen = l;
                const d = pos - p;
                const ds = DIST_TO_SYM[d];
                if (mCount > posStart && matchDSym[mCount - 1] === ds) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = d; }
                else { matchLen[mCount] = l; matchDist[mCount] = d; matchDSym[mCount] = ds; mCount++; }
                if (bestLen === maxLen || (doH6 && bestLen >= 6)) break;
                scanEnd = data[pos + bestLen]; scanEndM1 = data[pos + bestLen - 1];
              }
            }
            const next = chainArr[p & WIN_MASK];
            if (next >= p) break;
            p = next;
          }
        }
        const runH6Now = useH6 && maxLen >= 6 && bestLen < maxLen && rowL < maxLen && !useH2 && !useHB;
        if (runH6Now) {
          const b4 = data[pos + 4], b5 = data[pos + 5];
          const h6 = hash6(b0, b1, b2, b3, b4, b5);
          let p6 = head6[h6];
          let chain6 = chainLimit > 96 ? 96 : chainLimit;
          let curBest = bestLen < 5 ? 5 : bestLen;
          let scanEnd6 = data[pos + curBest], scanEnd6M1 = data[pos + curBest - 1];
          while (p6 >= minPos && chain6-- > 0) {
            if (data[p6 + curBest] === scanEnd6 && data[p6 + curBest - 1] === scanEnd6M1 &&
                data[p6] === b0 && data[p6 + 1] === b1 && data[p6 + 2] === b2 && data[p6 + 3] === b3 &&
                data[p6 + 4] === b4 && data[p6 + 5] === b5) {
              let l = 6;
              while (l < maxLen && data[p6 + l] === data[pos + l]) l++;
              if (l > bestLen) {
                bestLen = l;
                curBest = l;
                const d = pos - p6;
                const ds = DIST_TO_SYM[d];
                if (mCount > posStart && matchDSym[mCount - 1] === ds) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = d; }
                else { matchLen[mCount] = l; matchDist[mCount] = d; matchDSym[mCount] = ds; mCount++; }
                if (bestLen === maxLen) break;
                scanEnd6 = data[pos + curBest]; scanEnd6M1 = data[pos + curBest - 1];
              }
            }
            const next = prev6[p6 & WIN_MASK];
            if (next >= p6) break;
            p6 = next;
          }
        }
      }
      prev4[pos & WIN_MASK] = head4[h4];
      head4[h4] = pos;
      if (useH6 && maxLen >= 6) {
        const h6 = hash6(b0, b1, b2, b3, data[pos + 4], data[pos + 5]);
        prev6[pos & WIN_MASK] = head6[h6];
        head6[h6] = pos;
      }
    }

    // Neon #3: Stride-aligned O(1) probing at rowBytes, 2*rowBytes, 3*rowBytes, 4*rowBytes
    if (bestLen < maxLen) {
      if (rowL > bestLen) {
        bestLen = rowL;
        if (mCount > posStart && matchDSym[mCount - 1] === rowSym) { matchLen[mCount - 1] = rowL; matchDist[mCount - 1] = rowBytes; }
        else { matchLen[mCount] = rowL; matchDist[mCount] = rowBytes; matchDSym[mCount] = rowSym; mCount++; }
      }
      for (let mul = 2; mul <= 4 && bestLen < maxLen; mul++) {
        const rd = rowBytes * mul;
        if (rd > WIN_SIZE || pos < rd) break;
        const sp = pos - rd;
        if (data[sp] === b0 && data[sp + 1] === b1 && data[sp + 2] === b2) {
          let l = 3; while (l < maxLen && data[sp + l] === data[pos + l]) l++;
          if (l > bestLen) {
            bestLen = l; const ds = DIST_TO_SYM[rd];
            if (mCount > posStart && matchDSym[mCount - 1] === ds) { matchLen[mCount - 1] = l; matchDist[mCount - 1] = rd; }
            else { matchLen[mCount] = l; matchDist[mCount] = rd; matchDSym[mCount] = ds; mCount++; }
          }
        }
      }
    }

    prev3[pos & WIN_MASK] = head3[h3];
    head3[h3] = pos;
    if (sHere >= 3) {
      const sKey = sHere > 255 ? 255 : sHere;
      const h2 = (sKey << 8) | b0;
      prev2[pos & WIN_MASK] = head2[h2];
      head2[h2] = pos;
    }
    if (hasSameBpp && sameBpp[i] >= bpp * 2 && maxLen >= 4) {
      const sbKey = sameBpp[i] > 255 ? 255 : sameBpp[i];
      const hb = ((sbKey << 8) ^ ((b0 * 31 + b1 * 17 + b2 * 7 + data[pos + 3]) & 0xff)) & 0xffff;
      prevB[pos & WIN_MASK] = headB[hb];
      headB[hb] = pos;
    }
  }
  matchOff[B] = mCount;

  const run258 = _mcRun258;
  const reach = _mcReach;
  let r258 = 0, prevDS = 99;
  for (let i = B - 1; i >= 0; i--) {
    const mStart = matchOff[i], mEnd = matchOff[i + 1];
    const maxL = mEnd > mStart ? matchLen[mEnd - 1] : 0;
    reach[i] = i + maxL;
    if (maxL === 258) {
      const ds = matchDSym[mEnd - 1];
      if (prevDS < 99 && (ds - prevDS < 4) && !(prevDS <= 3 && ds > 3)) {
        r258 = r258 < 600 ? r258 + 1 : 600;
      } else {
        r258 = 1;
      }
      prevDS = ds;
      run258[i] = r258;
    } else {
      r258 = 0; prevDS = 99;
      run258[i] = 0;
    }
  }

  // Truly sparse peaks: only genuine NEW match starts (exclude sliding continuations of same distance!)
  const peaks = _mcPeaks;
  let numPeaks = 0;
  let prevBestDist = -1;
  for (let i = 0; i < B; i++) {
    const mStart = matchOff[i], mEnd = matchOff[i + 1];
    if (mEnd === mStart) { prevBestDist = -1; continue; }
    const curDist = matchDist[mEnd - 1];
    const is258Mid = i > 0 && run258[i] > 0 && run258[i - 1] > 1;
    if (!is258Mid) {
      if (i === 0 || reach[i] > reach[i - 1] + 1 || (reach[i] > reach[i - 1] && curDist !== prevBestDist)) {
        peaks[numPeaks++] = i;
      }
    }
    prevBestDist = curDist;
  }
  peaks[numPeaks] = B + 1000;
  const nextPeakIdx = _mcNextPeak;
  let pi = 0;
  for (let i = 0; i <= B; i++) {
    while (peaks[pi] < i) pi++;
    nextPeakIdx[i] = pi;
  }

  return { matchOff, matchLen, matchDist, matchDSym, run258, reach, peaks, nextPeakIdx, sameRow, hasSameRow };
}

const dpParetoMin = new Int32Array(4096);
let _dpCap = 0, _dpCosts = null, _dpPathLen = null, _dpPathDist = null, _dpRevLL = null, _dpRevD = null;
function ensureDpBufs(n) {
  if (n > _dpCap) {
    _dpCap = n;
    _dpCosts = new Int32Array(n + 1);
    _dpPathLen = new Uint16Array(n + 1);
    _dpPathDist = new Uint16Array(n + 1);
    _dpRevLL = new Uint16Array(n);
    _dpRevD = new Uint16Array(n);
  }
}

function dpForwardPass(
  data, bStart, subOff, subLen, bpp, rowBytes, subEndAbs,
  costs, pathLen, pathDist, litCost, lenCost, distSymCost,
  rowBeats, anyRowBeat, rowDCost, len258Cost,
  matchOff, matchLen, matchDist, matchDSym, run258, reach, peaks, nextPeakIdx, sameRow
) {
  const denseMax = 16;
  for (let i = 0; i < subLen; i++) {
    const ci = subOff + i;
    const c0 = costs[i];
    const rem = subLen - i;
    const cLit = c0 + litCost[data[bStart + ci]];
    if (cLit < costs[i + 1]) {
      costs[i + 1] = cLit; pathLen[i + 1] = 1; pathDist[i + 1] = 0;
    }

    const mStart = matchOff[ci];
    const mEnd = matchOff[ci + 1];
    if (mStart === mEnd || rem < 3) continue;

    const r258 = run258[ci];
    if (r258 > 8 && rem >= 258 && ci > subOff && run258[ci - 1] > 8) {
      const lastIdx = mEnd - 1;
      const d258 = matchDist[lastIdx];
      const dc258 = distSymCost[matchDSym[lastIdx]];
      const bc258 = c0 + dc258;
      const mc258 = bc258 + len258Cost;
      if (mc258 < costs[i + 258]) {
        costs[i + 258] = mc258; pathLen[i + 258] = 258; pathDist[i + 258] = d258;
      }
      if (r258 <= 5 || rem <= 262) {
        for (let l = 255; l <= 257; l++) {
          const mc = bc258 + lenCost[l];
          if (mc < costs[i + l]) { costs[i + l] = mc; pathLen[i + l] = l; pathDist[i + l] = d258; }
        }
      }
      if (d258 > bpp) {
        if (r258 >= 3 && r258 < 258) {
          const lEnd = r258 + 1 < 258 ? r258 + 1 : 257;
          const lStart = r258 - 2 >= 3 ? r258 - 2 : 3;
          for (let l = lStart; l <= lEnd; l++) {
            const mc = bc258 + lenCost[l];
            if (mc < costs[i + l]) { costs[i + l] = mc; pathLen[i + l] = l; pathDist[i + l] = d258; }
          }
        }
        let prevL = 2;
        for (let k = mStart; k < lastIdx; k++) {
          const dc = distSymCost[matchDSym[k]];
          const eLen = matchLen[k];
          if (dc < dc258) {
            const d0 = matchDist[k];
            const bc = c0 + dc;
            const lim = eLen < 16 ? eLen : 16;
            for (let l = prevL + 1; l <= lim; l++) {
              const mc = bc + lenCost[l];
              if (mc < costs[i + l]) { costs[i + l] = mc; pathLen[i + l] = l; pathDist[i + l] = d0; }
            }
            if (eLen > 16) {
              const mcF = bc + lenCost[eLen];
              if (mcF < costs[i + eLen]) { costs[i + eLen] = mcF; pathLen[i + eLen] = eLen; pathDist[i + eLen] = d0; }
            }
          }
          prevL = eLen;
        }
      }
      continue;
    }

    const nMatch = mEnd - mStart;
    const rLCi = anyRowBeat ? sameRow[ci] : 0;
    if (nMatch === 1) {
      let eLen = matchLen[mStart];
      if (eLen > rem) eLen = rem;
      if (eLen > 2) {
        const ds = matchDSym[mStart];
        const eDist = matchDist[mStart];
        const bc = c0 + distSymCost[ds];
        if (eLen <= denseMax) {
          for (let l = 3; l <= eLen; l++) {
            const mc = bc + lenCost[l];
            const dst = i + l;
            if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
          }
        } else {
          for (let l = 3; l <= denseMax; l++) {
            const mc = bc + lenCost[l];
            const dst = i + l;
            if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
          }
          const tStart = eLen - 3 > denseMax ? eLen - 3 : denseMax + 1;
          for (let l = tStart; l <= eLen; l++) {
            const mc = bc + lenCost[l];
            const dst = i + l;
            if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
          }
          for (let b = 0; b < NUM_BTOPS; b++) {
            const bt = BUCKET_TOPS[b];
            if (bt >= tStart) break;
            if (bt > denseMax) {
              const mc = bc + lenCost[bt];
              const dst = i + bt;
              if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = bt; pathDist[dst] = eDist; }
            }
          }
          const endPosAbs = ci + eLen;
          const limP = endPosAbs < subEndAbs ? endPosAbs : subEndAbs;
          let pi = nextPeakIdx[ci + denseMax + 1];
          let p = peaks[pi];
          while (p < limP) {
            if (reach[p] > endPosAbs) {
              const l = p - ci;
              const mc = bc + lenCost[l];
              const dst = i + l;
              if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
            }
            p = peaks[++pi];
          }
        }
        if (rLCi > 2 && rowBeats[ds]) {
          const rLim = rLCi < eLen ? rLCi : eLen;
          const rbc = c0 + rowDCost;
          const rDense = rLim < denseMax ? rLim : denseMax;
          for (let l = 3; l <= rDense; l++) {
            const mc = rbc + lenCost[l];
            const dst = i + l;
            if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = rowBytes; }
          }
          if (rLim > denseMax) {
            const mcR = rbc + lenCost[rLim];
            const dst = i + rLim;
            if (mcR < costs[dst]) { costs[dst] = mcR; pathLen[dst] = rLim; pathDist[dst] = rowBytes; }
          }
        }
      }
      continue;
    }

    const paretoOk = nMatch >= 3 && nMatch <= 4096;
    let skip0 = false;
    if (paretoOk) {
      let minDC = 0x7fffffff;
      for (let k = mEnd - 1; k >= mStart; k--) {
        dpParetoMin[k - mStart] = minDC;
        const dcK = distSymCost[matchDSym[k]];
        if (dcK < minDC) minDC = dcK;
      }
    } else if (nMatch === 2) {
      skip0 = distSymCost[matchDSym[mStart + 1]] <= distSymCost[matchDSym[mStart]];
    }
    let prevL = 2;
    for (let k = mStart; k < mEnd; k++) {
      let eLen = matchLen[k];
      if (eLen > rem) eLen = rem;
      if (eLen <= prevL) break;
      const ds = matchDSym[k];
      if (paretoOk ? (dpParetoMin[k - mStart] <= distSymCost[ds]) : (k === mStart && skip0)) continue;
      const eDist = matchDist[k];
      const bc = c0 + distSymCost[ds];

      if (eLen <= denseMax) {
        for (let l = prevL + 1; l <= eLen; l++) {
          const mc = bc + lenCost[l];
          const dst = i + l;
          if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
        }
      } else {
        const denseEnd = prevL < denseMax ? denseMax : prevL;
        for (let l = prevL + 1; l <= denseEnd; l++) {
          const mc = bc + lenCost[l];
          const dst = i + l;
          if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
        }
        const tStart = eLen - 3 > denseEnd ? eLen - 3 : denseEnd + 1;
        for (let l = tStart; l <= eLen; l++) {
          const mc = bc + lenCost[l];
          const dst = i + l;
          if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
        }
        for (let b = 0; b < NUM_BTOPS; b++) {
          const bt = BUCKET_TOPS[b];
          if (bt >= tStart) break;
          if (bt > denseEnd) {
            const mc = bc + lenCost[bt];
            const dst = i + bt;
            if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = bt; pathDist[dst] = eDist; }
          }
        }
        const endPosAbs = ci + eLen;
        const limP = endPosAbs < subEndAbs ? endPosAbs : subEndAbs;
        let pi = nextPeakIdx[ci + denseEnd + 1];
        let p = peaks[pi];
        while (p < limP) {
          if (reach[p] > endPosAbs) {
            const l = p - ci;
            const mc = bc + lenCost[l];
            const dst = i + l;
            if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = eDist; }
          }
          p = peaks[++pi];
        }
      }

      if (rLCi > prevL && rowBeats[ds]) {
        const rLim = rLCi < eLen ? rLCi : eLen;
        const rbc = c0 + rowDCost;
        const rDense = rLim < denseMax ? rLim : denseMax;
        for (let l = prevL + 1; l <= rDense; l++) {
          const mc = rbc + lenCost[l];
          const dst = i + l;
          if (mc < costs[dst]) { costs[dst] = mc; pathLen[dst] = l; pathDist[dst] = rowBytes; }
        }
        if (rLim > denseMax) {
          const mcR = rbc + lenCost[rLim];
          const dst = i + rLim;
          if (mcR < costs[dst]) { costs[dst] = mcR; pathLen[dst] = rLim; pathDist[dst] = rowBytes; }
        }
      }
      prevL = eLen;
      if (prevL === rem) break;
    }
  }
}

function runOptimalDP(data, bStart, subOff, subLen, bpp, rowBytes, numIters, initLLFreq, initDFreq, cache, allowLitProbe = false) {
  const { matchOff, matchLen, matchDist, matchDSym, run258, reach, peaks, nextPeakIdx, sameRow, hasSameRow } = cache;
  const SCALE = 128;
  const INF = 0x7fffffff;
  ensureDpBufs(subLen);
  const costs = _dpCosts;
  const pathLen = _dpPathLen;
  const pathDist = _dpPathDist;

  const litCost = new Int32Array(256);
  const lenCost = new Int32Array(259);
  const distSymCost = new Int32Array(30);
  const rowBeats = new Uint8Array(30);

  const llFreq = new Int32Array(286);
  const dFreq = new Int32Array(30);
  const prevLLFreq = new Float64Array(286);
  const prevDFreq = new Float64Array(30);
  const bestLLFreq = new Float64Array(286);
  const bestDFreq = new Float64Array(30);
  const effLLFreq = new Float64Array(286);
  const effDFreq = new Float64Array(30);
  const curLLLens = new Uint8Array(286);
  const curDLens = new Uint8Array(30);
  const pureLLFreq = new Int32Array(286);
  const pureDFreq = new Int32Array(30);
  const pureLLLens = new Uint8Array(286);
  const pureDLens = new Uint8Array(30);

  let sumLL0 = 0, sumD0 = 0;
  for (let i = 0; i < 286; i++) { prevLLFreq[i] = bestLLFreq[i] = initLLFreq[i]; sumLL0 += initLLFreq[i]; }
  for (let i = 0; i < 30; i++) { prevDFreq[i] = bestDFreq[i] = initDFreq[i]; sumD0 += initDFreq[i]; }
  const logLL0 = sumLL0 > 0 ? Math.log2(sumLL0) : 8.0;
  const logD0 = sumD0 > 0 ? Math.log2(sumD0) : 5.0;
  for (let i = 0; i < 256; i++) litCost[i] = Math.round((prevLLFreq[i] > 0 ? Math.max(0.5, logLL0 - Math.log2(prevLLFreq[i])) : logLL0 + 1.0) * SCALE);
  for (let l = 3; l <= 258; l++) {
    const f = prevLLFreq[LEN_TO_SYM[l]];
    lenCost[l] = Math.round(((f > 0 ? Math.max(0.5, logLL0 - Math.log2(f)) : logLL0 + 1.0) + LEN_TO_EXTRA[l]) * SCALE);
  }
  for (let d = 0; d < 30; d++) {
    const f = prevDFreq[d];
    distSymCost[d] = Math.round(((f > 0 ? Math.max(0.5, logD0 - Math.log2(f)) : logD0 + 1.0) + DIST_EXTRA[d]) * SCALE);
  }

  let bestBits = 1e18, bestType = 2, bestLitLen = null, bestDist = null, bestCount = 0;
  const bestLLLens = new Uint8Array(286);
  const bestDLens = new Uint8Array(30);
  const revLitLen = _dpRevLL;
  const revDist = _dpRevD;
  const rowSym = rowBytes <= WIN_SIZE ? DIST_TO_SYM[rowBytes] : 29;
  const subEndAbs = subOff + subLen;

  let rngS = (0x12345678 ^ subLen ^ (subOff << 3)) | 1;
  let noImprove = 0;
  let polishStage = 0;
  let polishBitsBefore = 0;
  let pureLiteralChecked = false;
  const doLitProbe = allowLitProbe && subLen >= 512 && numIters >= 3;
  let basin0Bits = 1e18;

  for (let iter = 0; iter < numIters; iter++) {
    if (iter === 1 && doLitProbe) {
      // Basin 2 probe: raw literal histogram + small match priors (escapes match-heavy local minimum on smooth photos!)
      const rawCnt = new Int32Array(256);
      for (let j = 0; j < subLen; j++) rawCnt[data[bStart + subOff + j]]++;
      const totL = subLen + 30;
      const logL = Math.log2(totL);
      const logD1 = Math.log2(30);
      for (let i = 0; i < 256; i++) {
        const f = rawCnt[i];
        litCost[i] = Math.round((f > 0 ? Math.max(0.5, logL - Math.log2(f)) : logL + 2.0) * SCALE);
      }
      for (let l = 3; l <= 258; l++) lenCost[l] = Math.round((logL + LEN_TO_EXTRA[l]) * SCALE);
      for (let d = 0; d < 30; d++) distSymCost[d] = Math.round((logD1 + DIST_EXTRA[d]) * SCALE);
    }
    costs.fill(INF, 0, subLen + 1);
    costs[0] = 0;
    const len258Cost = lenCost[258];
    const rowDCost = distSymCost[rowSym];
    let anyRowBeat = 0;
    if (hasSameRow) {
      for (let d = 0; d < 30; d++) {
        const b = rowDCost < distSymCost[d] ? 1 : 0;
        rowBeats[d] = b; anyRowBeat |= b;
      }
    }

    dpForwardPass(
      data, bStart, subOff, subLen, bpp, rowBytes, subEndAbs,
      costs, pathLen, pathDist, litCost, lenCost, distSymCost,
      rowBeats, anyRowBeat, rowDCost, len258Cost,
      matchOff, matchLen, matchDist, matchDSym, run258, reach, peaks, nextPeakIdx, sameRow
    );

    let cnt = 0, cur = subLen, extraBits = 0;
    llFreq.fill(0); dFreq.fill(0);
    while (cur > 0) {
      const l = pathLen[cur], d = pathDist[cur];
      cur -= l;
      if (l === 1) {
        const lit = data[bStart + subOff + cur];
        revLitLen[cnt] = lit; revDist[cnt] = 0; llFreq[lit]++;
      } else {
        revLitLen[cnt] = 256 + l; revDist[cnt] = d;
        llFreq[LEN_TO_SYM[l]]++;
        dFreq[DIST_TO_SYM[d]]++;
        extraBits += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
      }
      cnt++;
    }
    llFreq[256] = 1;

    const dynBits = calcBlockDynamicBits(llFreq, dFreq, extraBits, curLLLens, curDLens, true);
    const fixBits = calcBlockFixedBits(llFreq, dFreq, extraBits);
    const storedBits = 3 + 7 + 32 + subLen * 8;
    let iterBits = dynBits, iterType = 2;
    if (fixBits < iterBits) { iterBits = fixBits; iterType = 1; }
    if (storedBits < iterBits && subLen <= 65535) { iterBits = storedBits; iterType = 0; }

    if (iterBits < bestBits) {
      bestBits = iterBits; bestType = iterType; bestCount = cnt;
      bestLitLen = new Uint16Array(cnt);
      bestDist = new Uint16Array(cnt);
      for (let j = 0; j < cnt; j++) {
        bestLitLen[j] = revLitLen[cnt - 1 - j];
        bestDist[j] = revDist[cnt - 1 - j];
      }
      bestLLLens.set(curLLLens);
      bestDLens.set(curDLens);
      for (let i = 0; i < 286; i++) bestLLFreq[i] = llFreq[i];
      for (let i = 0; i < 30; i++) bestDFreq[i] = dFreq[i];
      noImprove = 0;
    } else {
      noImprove++;
    }

    let litSymCount = 0;
    for (let i = 0; i < 256; i++) litSymCount += llFreq[i];
    if (!pureLiteralChecked && cnt - litSymCount < cnt * 0.05) {
      pureLiteralChecked = true;
      pureLLFreq.fill(0);
      for (let j = 0; j < subLen; j++) pureLLFreq[data[bStart + subOff + j]]++;
      pureLLFreq[256] = 1;
      pureDFreq.fill(0);
      const pDyn = calcBlockDynamicBits(pureLLFreq, pureDFreq, 0, pureLLLens, pureDLens, true);
      const pFix = calcBlockFixedBits(pureLLFreq, pureDFreq, 0);
      const pBits = pDyn < pFix ? pDyn : pFix;
      if (pBits < bestBits) {
        bestBits = pBits; bestType = pDyn < pFix ? 2 : 1; bestCount = subLen;
        bestLitLen = new Uint16Array(subLen);
        bestDist = new Uint16Array(subLen);
        for (let j = 0; j < subLen; j++) bestLitLen[j] = data[bStart + subOff + j];
        bestLLLens.set(pureLLLens);
        bestDLens.set(pureDLens);
        for (let i = 0; i < 286; i++) bestLLFreq[i] = pureLLFreq[i];
        for (let i = 0; i < 30; i++) bestDFreq[i] = pureDFreq[i];
      }
    }

    if (polishStage >= 4) break;
    const enterPolish = polishStage >= 1 || (iter >= numIters - 3) || (iter >= 5 && noImprove >= 3);
    if (enterPolish && bestType === 2) {
      if (polishStage >= 1 && !(bestBits < polishBitsBefore)) break;
      polishBitsBefore = bestBits;
      polishStage++;
      for (let i = 0; i < 256; i++) litCost[i] = (bestLLLens[i] > 0 ? bestLLLens[i] : 16) * SCALE;
      for (let l = 3; l <= 258; l++) {
        const bl = bestLLLens[LEN_TO_SYM[l]];
        lenCost[l] = ((bl > 0 ? bl : 16) + LEN_TO_EXTRA[l]) * SCALE;
      }
      for (let d = 0; d < 30; d++) {
        const bd = bestDLens[d];
        distSymCost[d] = ((bd > 0 ? bd : 16) + DIST_EXTRA[d]) * SCALE;
      }
    } else if (enterPolish) {
      break;
    } else {
      if (iter === 0) basin0Bits = iterBits;
      if (iter === 1 && doLitProbe) {
        if (iterBits < basin0Bits) {
          for (let i = 0; i < 286; i++) prevLLFreq[i] = llFreq[i];
          for (let i = 0; i < 30; i++) prevDFreq[i] = dFreq[i];
        } else {
          for (let i = 0; i < 286; i++) prevLLFreq[i] = bestLLFreq[i];
          for (let i = 0; i < 30; i++) prevDFreq[i] = bestDFreq[i];
        }
      } else {
        const wNew = noImprove === 0 ? 1.0 : 0.5;
        const wOld = 1.0 - wNew;
        for (let i = 0; i < 286; i++) prevLLFreq[i] = wOld * prevLLFreq[i] + wNew * llFreq[i];
        for (let i = 0; i < 30; i++) prevDFreq[i] = wOld * prevDFreq[i] + wNew * dFreq[i];
      }
      const jitter = iter >= 3 && noImprove >= 2;
      let sumLL = 0, sumD = 0;
      for (let i = 0; i < 286; i++) {
        let f = jitter ? (0.5 * bestLLFreq[i] + 0.5 * prevLLFreq[i]) : prevLLFreq[i];
        if (jitter) {
          rngS ^= rngS << 13; rngS ^= rngS >>> 17; rngS ^= rngS << 5;
          if ((rngS & 15) === 0) {
            rngS ^= rngS << 13; rngS ^= rngS >>> 17; rngS ^= rngS << 5;
            f = bestLLFreq[(rngS >>> 0) % 286];
          }
        }
        effLLFreq[i] = f; sumLL += f;
      }
      for (let i = 0; i < 30; i++) {
        let f = jitter ? (0.5 * bestDFreq[i] + 0.5 * prevDFreq[i]) : prevDFreq[i];
        if (jitter) {
          rngS ^= rngS << 13; rngS ^= rngS >>> 17; rngS ^= rngS << 5;
          if ((rngS & 15) === 0) {
            rngS ^= rngS << 13; rngS ^= rngS >>> 17; rngS ^= rngS << 5;
            f = bestDFreq[(rngS >>> 0) % 30];
          }
        }
        effDFreq[i] = f; sumD += f;
      }
      const logLL = sumLL > 0 ? Math.log2(sumLL) : 8.0;
      const logD = sumD > 0 ? Math.log2(sumD) : 5.0;
      for (let i = 0; i < 256; i++) {
        const f = effLLFreq[i];
        litCost[i] = Math.round((f > 0 ? Math.max(0.5, logLL - Math.log2(f)) : logLL + 2.0) * SCALE);
      }
      for (let l = 3; l <= 258; l++) {
        const f = effLLFreq[LEN_TO_SYM[l]];
        lenCost[l] = Math.round(((f > 0 ? Math.max(0.5, logLL - Math.log2(f)) : logLL + 2.0) + LEN_TO_EXTRA[l]) * SCALE);
      }
      for (let d = 0; d < 30; d++) {
        const f = effDFreq[d];
        distSymCost[d] = Math.round(((f > 0 ? Math.max(0.5, logD - Math.log2(f)) : logD + 1.0) + DIST_EXTRA[d]) * SCALE);
      }
    }
  }

  return {
    type: bestType,
    bits: bestBits,
    litLen: bestLitLen,
    dist: bestDist,
    count: bestCount,
    llLens: bestLLLens,
    dLens: bestDLens,
    bStart: bStart + subOff,
    bEnd: bStart + subOff + subLen,
  };
}

class BitWriter {
  constructor(initialCap = 65536) { this.buf = new Uint8Array(initialCap); this.pos = 0; this.acc = 0; this.bits = 0; }
  ensure(n) {
    if (this.pos + n <= this.buf.length) return;
    let cap = this.buf.length * 2; while (cap < this.pos + n) cap *= 2;
    const nb = new Uint8Array(cap); nb.set(this.buf.subarray(0, this.pos)); this.buf = nb;
  }
  writeBits(val, nBits) {
    this.acc |= (val << this.bits); this.bits += nBits;
    while (this.bits >= 8) {
      if (this.pos >= this.buf.length) this.ensure(1024);
      this.buf[this.pos++] = this.acc & 0xff; this.acc >>>= 8; this.bits -= 8;
    }
  }
  alignByte() {
    if (this.bits > 0) {
      if (this.pos >= this.buf.length) this.ensure(16);
      this.buf[this.pos++] = this.acc & 0xff; this.acc = 0; this.bits = 0;
    }
  }
  writeByte(b) { if (this.pos >= this.buf.length) this.ensure(1024); this.buf[this.pos++] = b & 0xff; }
  writeBytes(arr, start, end) {
    const len = end - start; this.ensure(len);
    this.buf.set(arr.subarray(start, end), this.pos); this.pos += len;
  }
  finish() { this.alignByte(); return this.buf.subarray(0, this.pos); }
}

function writeBlock(bw, block, data, isFinal) {
  const bfinal = isFinal ? 1 : 0;
  if (block.type === 0) {
    bw.writeBits(bfinal, 1); bw.writeBits(0, 2); bw.alignByte();
    const len = block.bEnd - block.bStart;
    bw.writeByte(len & 0xff); bw.writeByte((len >>> 8) & 0xff);
    bw.writeByte((~len) & 0xff); bw.writeByte(((~len) >>> 8) & 0xff);
    bw.writeBytes(data, block.bStart, block.bEnd);
    return;
  }
  let llCodes, llLens, dCodes, dLens;
  if (block.type === 1) {
    bw.writeBits(bfinal, 1); bw.writeBits(1, 2);
    llCodes = FIXED_LL_CODES; llLens = FIXED_LL_LENS;
    dCodes = FIXED_D_CODES; dLens = FIXED_D_LENS;
  } else {
    bw.writeBits(bfinal, 1); bw.writeBits(2, 2);
    llLens = block.llLens; dLens = block.dLens;
    const hdr = calcDynamicHeader(llLens, dLens, true);
    const clCodes = new Uint16Array(19);
    buildCanonicalCodes(clBestLens, 19, clCodes);
    bw.writeBits(hdr.hlit - 257, 5);
    bw.writeBits(hdr.hdist - 1, 5);
    bw.writeBits(hdr.hclen - 4, 4);
    for (let i = 0; i < hdr.hclen; i++) bw.writeBits(clBestLens[CL_ORDER[i]], 3);
    for (let i = 0; i < hdr.rleLen; i++) {
      const sym = clBestRle[i];
      bw.writeBits(clCodes[sym], clBestLens[sym]);
      if (sym === 16) bw.writeBits(clBestExtra[i], 2);
      else if (sym === 17) bw.writeBits(clBestExtra[i], 3);
      else if (sym === 18) bw.writeBits(clBestExtra[i], 7);
    }
    llCodes = new Uint16Array(286); dCodes = new Uint16Array(30);
    buildCanonicalCodes(llLens, 286, llCodes);
    buildCanonicalCodes(dLens, 30, dCodes);
  }
  const litLen = block.litLen, dist = block.dist, cnt = block.count;
  for (let i = 0; i < cnt; i++) {
    const v = litLen[i];
    if (v < 256) bw.writeBits(llCodes[v], llLens[v]);
    else {
      const len = v - 256, d = dist[i], ls = LEN_TO_SYM[len];
      bw.writeBits(llCodes[ls], llLens[ls]);
      const leb = LEN_TO_EXTRA[len];
      if (leb > 0) bw.writeBits(LEN_TO_EVAL[len], leb);
      const ds = DIST_TO_SYM[d];
      bw.writeBits(dCodes[ds], dLens[ds]);
      const deb = DIST_TO_EXTRA[d];
      if (deb > 0) bw.writeBits(DIST_TO_EVAL[d], deb);
    }
  }
  bw.writeBits(llCodes[256], llLens[256]);
}

function makeBlockFromSyms(subLL, subD) {
  const llF = new Int32Array(286);
  const dF = new Int32Array(30);
  let eb = 0;
  for (let k = 0; k < subLL.length; k++) {
    const v = subLL[k];
    if (v < 256) llF[v]++;
    else {
      const l = v - 256;
      llF[LEN_TO_SYM[l]]++;
      dF[DIST_TO_SYM[subD[k]]]++;
      eb += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[subD[k]];
    }
  }
  llF[256] = 1;
  const sLLLens = new Uint8Array(286);
  const sDLens = new Uint8Array(30);
  const dB = calcBlockDynamicBits(llF, dF, eb, sLLLens, sDLens, true);
  const fB = calcBlockFixedBits(llF, dF, eb);
  return {
    type: fB < dB ? 1 : 2, bits: fB < dB ? fB : dB,
    litLen: subLL, dist: subD, count: subLL.length,
    llLens: sLLLens, dLens: sDLens, bStart: 0, bEnd: 0,
  };
}

function findEmbedded2Cut(symLitLen, symDist, l, r) {
  const len = r - l;
  if (len < 600) return null;
  const K = 16;
  const pts = new Int32Array(K + 1);
  for (let i = 0; i <= K; i++) pts[i] = l + Math.floor((i * len) / K);
  const bps = new Float64Array(K);
  const litR = new Float64Array(K);
  for (let i = 0; i < K; i++) {
    let bytes = 0, lits = 0;
    const p0 = pts[i], p1 = pts[i + 1];
    for (let k = p0; k < p1; k++) {
      const v = symLitLen[k];
      if (v < 256) { bytes++; lits++; } else bytes += v - 256;
    }
    const cnt = Math.max(1, p1 - p0);
    bps[i] = bytes / cnt;
    litR[i] = lits / cnt;
  }
  let bestPair = null, bestGain = 80;
  const whole = estimateLZ77RangeBits(symLitLen, symDist, l, r);
  for (let i = 1; i < K - 1; i++) {
    const dev = Math.abs(Math.log2((bps[i] + 0.5) / (bps[i - 1] + 0.5))) + Math.abs(litR[i] - litR[i - 1]) * 2;
    if (dev < 0.35) continue;
    for (let w = 1; w <= 4 && i + w < K; w++) {
      const p1 = pts[i], p2 = pts[i + w];
      if (p1 - l < 60 || p2 - p1 < 60 || r - p2 < 60) continue;
      const c = estimateLZ77RangeBits(symLitLen, symDist, l, p1) +
                estimateLZ77RangeBits(symLitLen, symDist, p1, p2) +
                estimateLZ77RangeBits(symLitLen, symDist, p2, r);
      const g = whole - c;
      if (g > bestGain) { bestGain = g; bestPair = [p1, p2]; }
    }
  }
  return bestPair;
}

function refineAdjacentBoundary(a, b) {
  if (a.type === 0 || b.type === 0 || a.count < 40 || b.count < 40) return null;
  const totalCnt = a.count + b.count;
  const combLL = new Uint16Array(totalCnt);
  combLL.set(a.litLen.subarray(0, a.count), 0);
  combLL.set(b.litLen.subarray(0, b.count), a.count);
  const combD = new Uint16Array(totalCnt);
  combD.set(a.dist.subarray(0, a.count), 0);
  combD.set(b.dist.subarray(0, b.count), a.count);

  const lLL = new Int32Array(286), lD = new Int32Array(30);
  const rLL = new Int32Array(286), rD = new Int32Array(30);
  let lEx = 0, rEx = 0;
  for (let k = 0; k < a.count; k++) {
    const v = combLL[k];
    if (v < 256) lLL[v]++;
    else { const l = v - 256, d = combD[k]; lLL[LEN_TO_SYM[l]]++; lD[DIST_TO_SYM[d]]++; lEx += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d]; }
  }
  for (let k = a.count; k < totalCnt; k++) {
    const v = combLL[k];
    if (v < 256) rLL[v]++;
    else { const l = v - 256, d = combD[k]; rLL[LEN_TO_SYM[l]]++; rD[DIST_TO_SYM[d]]++; rEx += LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d]; }
  }

  let curP = a.count;
  const evalCur = () => {
    lLL[256] = 1; rLL[256] = 1;
    const cL = Math.min(calcBlockDynamicBits(lLL, lD, lEx, null, null, false), calcBlockFixedBits(lLL, lD, lEx));
    const cR = Math.min(calcBlockDynamicBits(rLL, rD, rEx, null, null, false), calcBlockFixedBits(rLL, rD, rEx));
    lLL[256] = 0; rLL[256] = 0;
    return cL + cR;
  };
  let bestP = curP;
  let bestC = evalCur();

  function moveTo(target) {
    while (curP < target) {
      const v = combLL[curP];
      if (v < 256) { lLL[v]++; rLL[v]--; }
      else {
        const l = v - 256, d = combD[curP];
        const ls = LEN_TO_SYM[l], ds = DIST_TO_SYM[d], eb = LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
        lLL[ls]++; rLL[ls]--; lD[ds]++; rD[ds]--; lEx += eb; rEx -= eb;
      }
      curP++;
    }
    while (curP > target) {
      curP--;
      const v = combLL[curP];
      if (v < 256) { lLL[v]--; rLL[v]++; }
      else {
        const l = v - 256, d = combD[curP];
        const ls = LEN_TO_SYM[l], ds = DIST_TO_SYM[d], eb = LEN_TO_EXTRA[l] + DIST_TO_EXTRA[d];
        lLL[ls]--; rLL[ls]++; lD[ds]--; rD[ds]++; lEx -= eb; rEx += eb;
      }
    }
  }

  const steps = [256, 64, 16, 4, 1];
  for (let si = 0; si < steps.length; si++) {
    const step = steps[si];
    for (let dir = -1; dir <= 1; dir += 2) {
      for (let tries = 0; tries < 4; tries++) {
        const cand = bestP + dir * step;
        if (cand < 32 || cand > totalCnt - 32) break;
        moveTo(cand);
        const c = evalCur();
        if (c < bestC) { bestC = c; bestP = cand; }
        else break;
      }
    }
  }
  if (bestP === a.count) return null;
  const na = makeBlockFromSyms(combLL.subarray(0, bestP), combD.subarray(0, bestP));
  const nb = makeBlockFromSyms(combLL.subarray(bestP, totalCnt), combD.subarray(bestP, totalCnt));
  if (na.bits + nb.bits < a.bits + b.bits) return [na, nb];
  return null;
}

const _zopSt = {
  head3: new Int32Array(H3_SIZE),
  prev3: new Int32Array(WIN_SIZE),
  head4: new Int32Array(H4_SIZE),
  prev4: new Int32Array(WIN_SIZE),
  head2: new Int32Array(65536),
  prev2: new Int32Array(WIN_SIZE),
  headB: new Int32Array(65536),
  prevB: new Int32Array(WIN_SIZE),
  head6: new Int32Array(H4_SIZE),
  prev6: new Int32Array(WIN_SIZE),
};

function zopfliDeflateZlib(data, bpp, rowBytes, numIters, maxChain, maxBlocks, seedByteSplits, useH6 = false) {
  let lazy = fastLazyLZ77(data, bpp, numIters <= 4 ? 24 : 48);

  let candSymSeeds = null;
  if (seedByteSplits !== null && seedByteSplits.length > 0) {
    const cs = [];
    let si = 0;
    for (let k = 0; k < seedByteSplits.length; k++) {
      const targetPos = seedByteSplits[k];
      while (si < lazy.numSyms && lazy.symPos[si] < targetPos) si++;
      if (si > 40 && si < lazy.numSyms - 40 && (cs.length === 0 || si - cs[cs.length - 1] >= 40)) cs.push(si);
    }
    if (cs.length > 0) candSymSeeds = cs;
  }

  const symSplits = splitLZ77Blocks(lazy.symLitLen, lazy.symDist, lazy.numSyms, maxBlocks, null, candSymSeeds);
  // Embedded-band 2-cut isolation on any remaining large intervals (handles [A | B | A] gallery/UI bands)
  let added2Cut = true;
  while (added2Cut && symSplits.length - 1 + 2 <= maxBlocks) {
    added2Cut = false;
    for (let i = 0; i < symSplits.length - 1; i++) {
      const l = symSplits[i], r = symSplits[i + 1];
      if (r - l < 2000) continue;
      const pair = findEmbedded2Cut(lazy.symLitLen, lazy.symDist, l, r);
      if (pair !== null) {
        symSplits.splice(i + 1, 0, pair[0], pair[1]);
        added2Cut = true;
        break;
      }
    }
  }

  const blocksSpec = [];
  for (let i = 0; i < symSplits.length - 1; i++) {
    const sl = symSplits[i], sr = symSplits[i + 1];
    const bStart = i === 0 ? 0 : lazy.symPos[sl];
    const bEnd = i === symSplits.length - 2 ? data.length : lazy.symPos[sr];
    if (bEnd <= bStart) continue;
    const initLL = new Int32Array(286);
    const initD = new Int32Array(30);
    for (let k = sl; k < sr; k++) {
      const v = lazy.symLitLen[k];
      if (v < 256) initLL[v]++;
      else { initLL[LEN_TO_SYM[v - 256]]++; initD[DIST_TO_SYM[lazy.symDist[k]]]++; }
    }
    initLL[256] = 1;
    let s = bStart;
    while (bEnd - s > 524288) {
      blocksSpec.push({ bStart: s, bEnd: s + 524288, initLL, initD });
      s += 524288;
    }
    blocksSpec.push({ bStart: s, bEnd, initLL, initD });
  }

  lazy = null;
  const st = _zopSt;
  st.head3.fill(-1); st.prev3.fill(-1);
  st.head4.fill(-1); st.prev4.fill(-1);
  st.head2.fill(-1); st.prev2.fill(-1);
  st.headB.fill(-1); st.prevB.fill(-1);
  if (useH6) { st.head6.fill(-1); st.prev6.fill(-1); }

  let outBlocks = [];
  for (let i = 0; i < blocksSpec.length; i++) {
    const sp = blocksSpec[i];
    const B = sp.bEnd - sp.bStart;
    const cache = buildBlockMatchCache(data, sp.bStart, sp.bEnd, bpp, rowBytes, maxChain, st, useH6);
    const blk = runOptimalDP(data, sp.bStart, 0, B, bpp, rowBytes, numIters, sp.initLL, sp.initD, cache, true);

    if (blk.type !== 0 && blk.count >= 300) {
      let subSplits = splitLZ77Blocks(blk.litLen, blk.dist, blk.count, 6, null);
      if (subSplits.length === 2 && blk.count >= 1200) {
        const pair = findEmbedded2Cut(blk.litLen, blk.dist, 0, blk.count);
        if (pair !== null) subSplits = splitLZ77Blocks(blk.litLen, blk.dist, blk.count, 6, [0, pair[0], pair[1], blk.count]);
      }
      if (subSplits.length > 2) {
        const origBits = estimateLZ77RangeBits(blk.litLen, blk.dist, 0, blk.count);
        let splitSum = 0;
        for (let j = 0; j < subSplits.length - 1; j++) {
          splitSum += estimateLZ77RangeBits(blk.litLen, blk.dist, subSplits[j], subSplits[j + 1]);
        }
        if (splitSum < origBits - 16) {
          const symOff = new Int32Array(blk.count + 1);
          let acc = 0;
          for (let k = 0; k < blk.count; k++) {
            symOff[k] = acc;
            const v = blk.litLen[k];
            acc += v < 256 ? 1 : (v - 256);
          }
          symOff[blk.count] = acc;

          const subBlks = [];
          let subTotalBits = 0;
          const doReDp = false;
          for (let j = 0; j < subSplits.length - 1; j++) {
            const sl = subSplits[j], sr = subSplits[j + 1];
            const rawSub = makeBlockFromSyms(blk.litLen.subarray(sl, sr), blk.dist.subarray(sl, sr));
            let chosenSub = rawSub;
            if (doReDp) {
              const bOff = symOff[sl], bLen = symOff[sr] - bOff;
              const subLL = new Int32Array(286);
              const subD = new Int32Array(30);
              for (let k = sl; k < sr; k++) {
                const v = blk.litLen[k];
                if (v < 256) subLL[v]++;
                else { subLL[LEN_TO_SYM[v - 256]]++; subD[DIST_TO_SYM[blk.dist[k]]]++; }
              }
              subLL[256] = 1;
              const reBlk = runOptimalDP(data, sp.bStart, bOff, bLen, bpp, rowBytes, 5, subLL, subD, cache, false);
              if (reBlk.bits <= rawSub.bits) chosenSub = reBlk;
            }
            subBlks.push(chosenSub);
            subTotalBits += chosenSub.bits;
          }
          if (subTotalBits < blk.bits) {
            for (let j = 0; j < subBlks.length; j++) outBlocks.push(subBlks[j]);
            continue;
          }
        }
      }
    }
    outBlocks.push(blk);
  }

  // Monotonic post-DP exact boundary shifting between adjacent blocks
  if (outBlocks.length > 1) {
    for (let pass = 0; pass < 2; pass++) {
      let moved = false;
      for (let i = 0; i < outBlocks.length - 1; i++) {
        const res = refineAdjacentBoundary(outBlocks[i], outBlocks[i + 1]);
        if (res !== null) { outBlocks[i] = res[0]; outBlocks[i + 1] = res[1]; moved = true; }
      }
      if (!moved) break;
    }
  }

  // Exact adjacent-block merge using true RLE-optimized block bit counts!
  let merged = true;
  while (merged && outBlocks.length > 1) {
    merged = false;
    for (let i = 0; i < outBlocks.length - 1; i++) {
      const a = outBlocks[i], b = outBlocks[i + 1];
      if (a.type === 0 || b.type === 0) continue;
      const combLL = new Uint16Array(a.count + b.count);
      combLL.set(a.litLen.subarray(0, a.count), 0); combLL.set(b.litLen.subarray(0, b.count), a.count);
      const combD = new Uint16Array(a.count + b.count);
      combD.set(a.dist.subarray(0, a.count), 0); combD.set(b.dist.subarray(0, b.count), a.count);
      const mb = makeBlockFromSyms(combLL, combD);
      if (mb.bits < a.bits + b.bits) {
        outBlocks.splice(i, 2, mb);
        merged = true;
        break;
      }
    }
  }

  const bw = new BitWriter(Math.max(4096, data.length >>> 3));
  bw.writeByte(0x78); bw.writeByte(0xda);
  for (let i = 0; i < outBlocks.length; i++) writeBlock(bw, outBlocks[i], data, i === outBlocks.length - 1);
  bw.alignByte();
  const adl = adler32(data);
  bw.writeByte((adl >>> 24) & 0xff);
  bw.writeByte((adl >>> 16) & 0xff);
  bw.writeByte((adl >>> 8) & 0xff);
  bw.writeByte(adl & 0xff);
  return bw.finish();
}

// ============================================================================
// 3. Image Analysis, Colour Forms & Smart Palette Orderings
// ============================================================================

function analyzeImage(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true, tooMany = false;
  const counts = new Map();

  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!tooMany) {
      const key = (((r << 24) | (g << 16) | (b << 8) | a) >>> 0);
      const prev = counts.get(key);
      if (prev === undefined) {
        if (counts.size === 256) tooMany = true;
        else counts.set(key, 1);
      } else counts.set(key, prev + 1);
    }
  }

  let colours = null;
  if (!tooMany) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({ key, r: (key >>> 24) & 0xff, g: (key >>> 16) & 0xff, b: (key >>> 8) & 0xff, a: key & 0xff, count });
    }
  }
  return { opaque, grey, colours };
}

function findTransparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : ((rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2]);
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : ((rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2]);
    if (v === key) return null;
  }
  return key;
}

let _palPool = [];
let _palPoolIdx = 0;
let _adjIdxBuf = null;
let _nonPalSamples = null;

function allocPalIndices(n) {
  let buf = _palPool[_palPoolIdx];
  if (!buf || buf.length < n) {
    buf = new Uint8Array(n);
    _palPool[_palPoolIdx] = buf;
  }
  _palPoolIdx++;
  return buf.subarray(0, n);
}

function buildPaletteForm(rgba, orderedEntries) {
  const k = orderedEntries.length;
  const idxMap = new Map();
  const plte = new Uint8Array(k * 3);
  let trnsLen = 0;
  for (let i = 0; i < k; i++) {
    const c = orderedEntries[i];
    idxMap.set(c.key, i);
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) trnsLen = i + 1;
  }
  let trns = null;
  if (trnsLen > 0) {
    trns = new Uint8Array(trnsLen);
    for (let i = 0; i < trnsLen; i++) trns[i] = orderedEntries[i].a;
  }
  const n = rgba.length >>> 2;
  const indices = allocPalIndices(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = (((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
    indices[i] = idxMap.get(key);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function orderPaletteAdjacency(rgba, width, height, colours, use2Opt = false) {
  const k = colours.length;
  const baseIdx = new Map();
  for (let i = 0; i < k; i++) baseIdx.set(colours[i].key, i);
  const adj = new Float64Array(k * k);
  const n = width * height;
  if (_adjIdxBuf === null || _adjIdxBuf.length < n) _adjIdxBuf = new Uint8Array(n);
  const idxBuf = _adjIdxBuf.subarray(0, n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = (((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
    idxBuf[i] = baseIdx.get(key);
  }
  const hW = use2Opt ? 2 : 1;
  const leftEdge = new Int32Array(k);
  for (let y = 0; y < height; y++) {
    const row = y * width;
    leftEdge[idxBuf[row]]++;
    for (let x = 0; x < width; x++) {
      const u = idxBuf[row + x];
      if (x + 1 < width) { const v = idxBuf[row + x + 1]; if (u !== v) { adj[u * k + v] += hW; adj[v * k + u] += hW; } }
      if (y + 1 < height) { const v = idxBuf[row + width + x]; if (u !== v) { adj[u * k + v] += 1; adj[v * k + u] += 1; } }
    }
  }
  const trans = [], opaq = [];
  for (let i = 0; i < k; i++) { if (colours[i].a !== 255) trans.push(i); else opaq.push(i); }
  trans.sort((i, j) => colours[i].a - colours[j].a || colours[j].count - colours[i].count || colours[i].key - colours[j].key);
  if (opaq.length > 2) {
    if (use2Opt) opaq.sort((i, j) => leftEdge[j] - leftEdge[i] || colours[j].count - colours[i].count || colours[i].key - colours[j].key);
    else opaq.sort((i, j) => colours[j].count - colours[i].count || colours[i].key - colours[j].key);
    const used = new Uint8Array(k);
    const path = [opaq[0]]; used[opaq[0]] = 1;
    for (let step = 1; step < opaq.length; step++) {
      const prev = path[step - 1];
      let best = -1, bestW = -1;
      for (let j = 0; j < opaq.length; j++) {
        const cand = opaq[j];
        if (used[cand]) continue;
        const w = adj[prev * k + cand];
        if (w > bestW || (w === bestW && best >= 0 && colours[cand].count > colours[best].count)) { bestW = w; best = cand; }
      }
      path.push(best); used[best] = 1;
    }
    if (use2Opt && path.length >= 4 && path.length <= 64) {
      const m = path.length;
      let improved = true, passes = 0;
      while (improved && passes++ < 40) {
        improved = false;
        for (let i = 1; i < m - 2; i++) {
          for (let j = i + 1; j < m - 1; j++) {
            const a = path[i - 1], b = path[i], c = path[j], d = path[j + 1];
            if (adj[a * k + c] + adj[b * k + d] > adj[a * k + b] + adj[c * k + d]) {
              for (let l = i, r = j; l < r; l++, r--) { const tmp = path[l]; path[l] = path[r]; path[r] = tmp; }
              improved = true;
            }
          }
        }
      }
    }
    opaq.length = 0;
    for (let i = 0; i < path.length; i++) opaq.push(path[i]);
  }
  const ordered = [];
  for (let i = 0; i < trans.length; i++) ordered.push(colours[trans[i]]);
  for (let i = 0; i < opaq.length; i++) ordered.push(colours[opaq[i]]);
  return ordered;
}

function buildForms(rgba, width, height) {
  _palPoolIdx = 0;
  const { opaque, grey, colours } = analyzeImage(rgba);
  const forms = [];

  if (colours !== null) {
    const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
    const byFreq = [...colours].sort((x, y) => {
      const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
      if (tx !== ty) return tx - ty;
      if (tx === 0 && x.a !== y.a) return x.a - y.a;
      return y.count - x.count || x.key - y.key;
    });
    forms.push({ ...buildPaletteForm(rgba, byFreq), isPalette: true, tryAdaptive: false, greyPal: grey, palColours: byFreq });

    if (!grey) {
      if (opaque && byFreq.length > 1) {
        const edgeCnt = new Map();
        for (let y = 0; y < height; y++) {
          const dL = y * width * 4;
          const kL = (((rgba[dL] << 24) | (rgba[dL + 1] << 16) | (rgba[dL + 2] << 8) | rgba[dL + 3]) >>> 0);
          edgeCnt.set(kL, (edgeCnt.get(kL) || 0) + 2);
          const dR = (y * width + width - 1) * 4;
          const kR = (((rgba[dR] << 24) | (rgba[dR + 1] << 16) | (rgba[dR + 2] << 8) | rgba[dR + 3]) >>> 0);
          edgeCnt.set(kR, (edgeCnt.get(kR) || 0) + 1);
        }
        let topEdgeKey = byFreq[0].key, topEdgeCnt = -1;
        for (const [k, cnt] of edgeCnt) { if (cnt > topEdgeCnt) { topEdgeCnt = cnt; topEdgeKey = k; } }
        if (topEdgeKey !== byFreq[0].key) {
          const first = byFreq.find((c) => c.key === topEdgeKey);
          forms.push({ ...buildPaletteForm(rgba, [first, ...byFreq.filter((c) => c.key !== topEdgeKey)]), isPalette: true, tryAdaptive: false, greyPal: false });
        }
      }

      const byLuma = [...colours].sort((x, y) => {
        const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
        if (tx !== ty) return tx - ty;
        if (tx === 0 && x.a !== y.a) return x.a - y.a;
        return lum(x) - lum(y) || x.key - y.key;
      });
      forms.push({ ...buildPaletteForm(rgba, byLuma), isPalette: true, tryAdaptive: true, greyPal: false });
      const byAdj = orderPaletteAdjacency(rgba, width, height, colours, false);
      forms.push({ ...buildPaletteForm(rgba, byAdj), isPalette: true, tryAdaptive: true, greyPal: false });
      const byAdj2 = orderPaletteAdjacency(rgba, width, height, colours, true);
      forms.push({ ...buildPaletteForm(rgba, byAdj2), isPalette: true, tryAdaptive: true, greyPal: false });
      return forms;
    } else if (colours.length <= 180) {
      // Grey ct=0 vs palette ct=3 crossover (gap-compacted luma + 2-opt adjacency)
      const byLuma = [...colours].sort((x, y) => {
        const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
        if (tx !== ty) return tx - ty;
        if (tx === 0 && x.a !== y.a) return x.a - y.a;
        return lum(x) - lum(y) || x.key - y.key;
      });
      forms.push({ ...buildPaletteForm(rgba, byLuma), isPalette: true, tryAdaptive: true, greyPal: true });
      const byAdj2 = orderPaletteAdjacency(rgba, width, height, colours, true);
      forms.push({ ...buildPaletteForm(rgba, byAdj2), isPalette: true, tryAdaptive: true, greyPal: true });
    }
  }

  const tKey = opaque ? null : findTransparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = (opaque || tKey !== null) ? 0 : 4;
    if (tKey !== null) trns = Uint8Array.of(0, tKey);
  } else {
    ct = (opaque || tKey !== null) ? 2 : 6;
    if (tKey !== null) trns = Uint8Array.of(0, (tKey >>> 16) & 0xff, 0, (tKey >>> 8) & 0xff, 0, tKey & 0xff);
  }
  const bpp = CT_BPP[ct];
  const n = width * height;
  let samples;
  if (ct === 6) samples = rgba;
  else {
    const sLen = n * bpp;
    if (_nonPalSamples === null || _nonPalSamples.length < sLen) _nonPalSamples = new Uint8Array(sLen);
    samples = _nonPalSamples.subarray(0, sLen);
    if (ct === 0) for (let i = 0, d = 0; i < n; i++, d += 4) samples[i] = rgba[d];
    else if (ct === 4) for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 3]; }
    else for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 1]; samples[s + 2] = rgba[d + 2]; }
  }
  if (grey && opaque && ct === 0 && colours !== null && colours.length >= 40 && colours.length <= 250 && height >= 32) {
    const smForm = buildGreySmoothCCForm(samples, width, height, colours);
    if (smForm !== null) forms.push(smForm);
  }
  forms.push({ colourType: ct, bpp, samples, plte: null, trns, isPalette: false, tryAdaptive: true });
  return forms;
}

// V4-B: Automatic Monotonic Shadow-Ramp + Smooth-CC for greyscale images with anti-aliased UI/text over gradients
function buildGreySmoothCCForm(g, width, height, colours) {
  const n = width * height;
  const hist = new Int32Array(256);
  for (let i = 0; i < n; i++) hist[g[i]]++;
  const uniq = [];
  for (let v = 0; v < 256; v++) if (hist[v] > 0) uniq.push(v);
  const U = uniq.length;
  const freeSlots = 256 - U;
  if (freeSlots < 5) return null;

  const baseIdx = new Int32Array(256).fill(-1);
  for (let i = 0; i < U; i++) baseIdx[uniq[i]] = i;

  const adj = new Int32Array(256 * 256);
  for (let y = 0; y < height; y++) {
    const ro = y * width;
    for (let x = 0; x < width; x++) {
      const c = g[ro + x];
      const bc = baseIdx[c];
      if (x > 0) {
        const p = g[ro + x - 1];
        if (p !== c) {
          const d = bc - baseIdx[p];
          if (d >= 12 || d <= -12) { adj[(c << 8) | p]++; adj[(p << 8) | c]++; }
        }
      }
      if (y > 0) {
        const p = g[ro - width + x];
        if (p !== c) {
          const d = bc - baseIdx[p];
          if (d >= 12 || d <= -12) { adj[(c << 8) | p]++; adj[(p << 8) | c]++; }
        }
      }
    }
  }

  let maxW = 0, bestA = -1, bestB = -1;
  for (let i = 0; i < U; i++) {
    const u = uniq[i];
    const rowU = u << 8;
    for (let j = i + 1; j < U; j++) {
      const v = uniq[j];
      const w = adj[rowU | v];
      if (w > maxW) { maxW = w; bestA = u; bestB = v; }
    }
  }
  if (maxW < n * 0.005 || bestA < 0) return null;

  const S = [bestA, bestB];
  const inS = new Uint8Array(256);
  inS[bestA] = 1;
  inS[bestB] = 1;
  const maxRamp = Math.min(8, freeSlots);
  const minEdge = maxW * 0.05;

  while (S.length < maxRamp) {
    let bestM = -1, bestScore = 0;
    for (let i = 0; i < U; i++) {
      const m = uniq[i];
      if (inS[m]) continue;
      const bm = baseIdx[m];
      let tooClose = false;
      for (let k = 0; k < S.length; k++) {
        const d = bm - baseIdx[S[k]];
        if (d > -4 && d < 4) { tooClose = true; break; }
      }
      if (tooClose) continue;
      let conn = 0, sumW = 0;
      const rowM = m << 8;
      for (let k = 0; k < S.length; k++) {
        const w = adj[rowM | S[k]];
        if (w >= minEdge) conn++;
        sumW += w;
      }
      if (conn >= 2 && sumW > bestScore) { bestScore = sumW; bestM = m; }
    }
    if (bestM < 0) break;
    S.push(bestM);
    inS[bestM] = 1;
  }
  if (S.length < 3) return null;
  S.sort((a, b) => a - b);

  const P = U + S.length;
  const pal = new Uint8Array(P);
  for (let i = 0; i < U; i++) pal[i] = uniq[i];
  const shSlot = new Int32Array(256).fill(-1);
  for (let k = 0; k < S.length; k++) {
    pal[U + k] = S[k];
    shSlot[S[k]] = U + k;
  }

  // Smooth-CC: 4-connected components of multi-slot grey values
  const ccId = new Int32Array(n).fill(-1);
  const ccGrey = [];
  const ccStart = [];
  const ccEnd = [];
  const flatPix = new Int32Array(n);
  const queue = new Int32Array(n);
  let flatPos = 0;

  for (let i = 0; i < n; i++) {
    const v = g[i];
    if (!inS[v] || ccId[i] !== -1) continue;
    const cid = ccGrey.length;
    ccGrey.push(v);
    ccStart.push(flatPos);
    let qh = 0, qt = 0;
    queue[qt++] = i;
    ccId[i] = cid;
    while (qh < qt) {
      const p = queue[qh++];
      flatPix[flatPos++] = p;
      const x = p % width;
      const y = (p - x) / width;
      if (x > 0 && ccId[p - 1] === -1 && g[p - 1] === v) { ccId[p - 1] = cid; queue[qt++] = p - 1; }
      if (x + 1 < width && ccId[p + 1] === -1 && g[p + 1] === v) { ccId[p + 1] = cid; queue[qt++] = p + 1; }
      if (y > 0 && ccId[p - width] === -1 && g[p - width] === v) { ccId[p - width] = cid; queue[qt++] = p - width; }
      if (y + 1 < height && ccId[p + width] === -1 && g[p + width] === v) { ccId[p + width] = cid; queue[qt++] = p + width; }
    }
    ccEnd.push(flatPos);
  }

  const edgeCost = (a, b) => {
    const d = a > b ? a - b : b - a;
    if (d === 0) return 0;
    if (d <= 2) return d * 1.2;
    if (d <= 5) return 2.4 + (d - 2) * 0.9;
    return 5.1 + Math.log2(d);
  };

  const idx = new Uint8Array(n);
  for (let i = 0; i < n; i++) idx[i] = inS[g[i]] ? shSlot[g[i]] : baseIdx[g[i]];

  const numCC = ccGrey.length;
  for (let pass = 0; pass < 6; pass++) {
    let changed = 0;
    for (let cid = 0; cid < numCC; cid++) {
      const v = ccGrey[cid];
      const s0 = baseIdx[v], s1 = shSlot[v];
      const st = ccStart[cid], en = ccEnd[cid];
      const curS = idx[flatPix[st]];
      let c0 = 0, c1 = 0;
      for (let j = st; j < en; j++) {
        const p = flatPix[j];
        const x = p % width;
        const y = (p - x) / width;
        if (y > 0 && ccId[p - width] !== cid) { const nb = idx[p - width]; c0 += 2.0 * edgeCost(s0, nb); c1 += 2.0 * edgeCost(s1, nb); }
        if (y + 1 < height && ccId[p + width] !== cid) { const nb = idx[p + width]; c0 += 2.0 * edgeCost(s0, nb); c1 += 2.0 * edgeCost(s1, nb); }
        if (x > 0 && ccId[p - 1] !== cid) { const nb = idx[p - 1]; c0 += edgeCost(s0, nb); c1 += edgeCost(s1, nb); }
        if (x + 1 < width && ccId[p + 1] !== cid) { const nb = idx[p + 1]; c0 += edgeCost(s0, nb); c1 += edgeCost(s1, nb); }
      }
      const bestS = c1 < c0 ? s1 : s0;
      if (bestS !== curS) {
        changed++;
        for (let j = st; j < en; j++) idx[flatPix[j]] = bestS;
      }
    }
    if (changed === 0) break;
  }

  // Fast pre-gate: compare f2 zlib-3 of Smooth-CC vs min(f0, f2) zlib-3 of raw greyscale
  const rb = width + 1;
  const total = height * rb;
  ensureScratchRaw(total);
  const tmpA = _scrRawA.subarray(0, total);
  const tmpB = _scrRawB.subarray(0, total);
  for (let y = 0; y < height; y++) {
    const off = y * rb, ro = y * width, po = ro - width;
    tmpA[off] = 2; tmpB[off] = 2;
    if (y === 0) {
      tmpA.set(idx.subarray(ro, ro + width), off + 1);
      tmpB.set(g.subarray(ro, ro + width), off + 1);
    } else {
      for (let x = 0; x < width; x++) {
        tmpA[off + 1 + x] = (idx[ro + x] - idx[po + x]) & 255;
        tmpB[off + 1 + x] = (g[ro + x] - g[po + x]) & 255;
      }
    }
  }
  const zIdxF2 = deflateSync(tmpA, { level: 3, memLevel: 8 }).length;
  const zRawF2 = deflateSync(tmpB, { level: 3, memLevel: 8 }).length;
  for (let y = 0; y < height; y++) {
    const off = y * rb, ro = y * width;
    tmpB[off] = 0;
    tmpB.set(g.subarray(ro, ro + width), off + 1);
  }
  const zRawF0 = deflateSync(tmpB, { level: 3, memLevel: 8 }).length;
  const plteOH = 12 + P * 3;
  if (zIdxF2 + plteOH + 400 >= (zRawF0 < zRawF2 ? zRawF0 : zRawF2)) return null;

  const plte = new Uint8Array(P * 3);
  for (let i = 0; i < P; i++) {
    const v = pal[i];
    plte[i * 3] = v; plte[i * 3 + 1] = v; plte[i * 3 + 2] = v;
  }
  return { colourType: 3, bpp: 1, samples: idx, plte, trns: null, isPalette: false, tryAdaptive: true };
}

// ============================================================================
// 4. Fast Precomputed 5-Filter Bank + Two-Stage Boundary-Snapped Strip Optimizer
// ============================================================================

let _all5Cap = 0;
let _all5Bufs = null;
let _scrCap = 0;
let _scrRawA = null, _scrRawB = null, _scrTmp = null;
const _pairsSeen = new Uint32Array(65536);
let _pairsStamp = 0;

function ensureScratchRaw(total) {
  if (total > _scrCap) {
    _scrCap = total;
    _scrRawA = new Uint8Array(total);
    _scrRawB = new Uint8Array(total);
    _scrTmp = new Uint8Array(total);
  }
}

function extractFilters(raw, height, rowBytes) {
  const f = new Uint8Array(height);
  for (let y = 0; y < height; y++) f[y] = raw[y * rowBytes];
  return f;
}

function makeUniformFilters(height, t) {
  const f = new Uint8Array(height);
  if (t !== 0) f.fill(t);
  return f;
}

function assembleFromAll5(all5, filters, height, rowBytes, out) {
  for (let y = 0; y < height; y++) {
    const off = y * rowBytes;
    out.set(all5[filters[y]].subarray(off, off + rowBytes), off);
  }
  return out;
}

function filterSamplesWithMap(samples, width, height, bpp, filters, out) {
  const stride = width * bpp, rowBytes = stride + 1;
  for (let y = 0; y < height; y++) {
    const ft = filters[y];
    const off = y * rowBytes, curOff = y * stride, prevOff = curOff - stride, dst = off + 1;
    out[off] = ft;
    if (ft === 0) {
      out.set(samples.subarray(curOff, curOff + stride), dst);
    } else if (ft === 1) {
      for (let i = 0; i < bpp; i++) out[dst + i] = samples[curOff + i];
      for (let i = bpp; i < stride; i++) out[dst + i] = samples[curOff + i] - samples[curOff + i - bpp];
    } else if (ft === 2) {
      if (y === 0) out.set(samples.subarray(curOff, curOff + stride), dst);
      else for (let i = 0; i < stride; i++) out[dst + i] = samples[curOff + i] - samples[prevOff + i];
    } else if (ft === 3) {
      if (y === 0) {
        for (let i = 0; i < bpp; i++) out[dst + i] = samples[curOff + i];
        for (let i = bpp; i < stride; i++) out[dst + i] = samples[curOff + i] - (samples[curOff + i - bpp] >> 1);
      } else {
        for (let i = 0; i < bpp; i++) out[dst + i] = samples[curOff + i] - (samples[prevOff + i] >> 1);
        for (let i = bpp; i < stride; i++) out[dst + i] = samples[curOff + i] - ((samples[curOff + i - bpp] + samples[prevOff + i]) >> 1);
      }
    } else {
      if (y === 0) {
        for (let i = 0; i < bpp; i++) out[dst + i] = samples[curOff + i];
        for (let i = bpp; i < stride; i++) out[dst + i] = samples[curOff + i] - samples[curOff + i - bpp];
      } else {
        for (let i = 0; i < bpp; i++) out[dst + i] = samples[curOff + i] - samples[prevOff + i];
        for (let i = bpp; i < stride; i++) {
          out[dst + i] = samples[curOff + i] - paeth(samples[curOff + i - bpp], samples[prevOff + i], samples[prevOff + i - bpp]);
        }
      }
    }
  }
  return out;
}

function precomputeAll5Filters(samples, width, height, bpp) {
  const stride = width * bpp, rowBytes = stride + 1, total = height * rowBytes;
  if (_all5Bufs === null || total > _all5Cap) {
    _all5Cap = total;
    _all5Bufs = [
      new Uint8Array(total), new Uint8Array(total), new Uint8Array(total),
      new Uint8Array(total), new Uint8Array(total),
    ];
  }
  const f0 = _all5Bufs[0].subarray(0, total);
  const f1 = _all5Bufs[1].subarray(0, total);
  const f2 = _all5Bufs[2].subarray(0, total);
  const f3 = _all5Bufs[3].subarray(0, total);
  const f4 = _all5Bufs[4].subarray(0, total);
  for (let y = 0; y < height; y++) {
    const off = y * rowBytes, curOff = y * stride, prevOff = curOff - stride, dst = off + 1;
    f0[off] = 0; f1[off] = 1; f2[off] = 2; f3[off] = 3; f4[off] = 4;
    f0.set(samples.subarray(curOff, curOff + stride), dst);
    for (let i = 0; i < bpp; i++) f1[dst + i] = samples[curOff + i];
    for (let i = bpp; i < stride; i++) f1[dst + i] = samples[curOff + i] - samples[curOff + i - bpp];
    if (y === 0) {
      f2.set(f0.subarray(dst, dst + stride), dst);
      for (let i = 0; i < bpp; i++) { const v = samples[curOff + i]; f3[dst + i] = v; f4[dst + i] = v; }
      for (let i = bpp; i < stride; i++) {
        const v = samples[curOff + i], a = samples[curOff + i - bpp];
        f3[dst + i] = v - (a >> 1); f4[dst + i] = v - a;
      }
    } else {
      for (let i = 0; i < bpp; i++) {
        const v = samples[curOff + i], b = samples[prevOff + i];
        f2[dst + i] = v - b; f3[dst + i] = v - (b >> 1); f4[dst + i] = v - b;
      }
      for (let i = bpp; i < stride; i++) {
        const v = samples[curOff + i], a = samples[curOff + i - bpp], b = samples[prevOff + i], c = samples[prevOff + i - bpp];
        f2[dst + i] = v - b; f3[dst + i] = v - ((a + b) >> 1); f4[dst + i] = v - paeth(a, b, c);
      }
    }
  }
  return [f0, f1, f2, f3, f4];
}

function buildMinsum(all5, height, rowBytes, raw) {
  for (let y = 0; y < height; y++) {
    const off = y * rowBytes;
    let bestT = 0, bestS = Infinity;
    for (let t = 0; t < 5; t++) {
      const f = all5[t]; let s = 0;
      for (let i = off + 1, end = off + rowBytes; i < end; i++) { const v = f[i]; s += v < 128 ? v : 256 - v; }
      if (s < bestS) { bestS = s; bestT = t; }
    }
    raw.set(all5[bestT].subarray(off, off + rowBytes), off);
  }
  return raw;
}

function buildPairs(all5, height, rowBytes, raw) {
  const seen = _pairsSeen;
  if (_pairsStamp > 0x70000000) { seen.fill(0); _pairsStamp = 0; }
  for (let y = 0; y < height; y++) {
    const off = y * rowBytes;
    let bestT = 0, bestC = Infinity;
    for (let t = 0; t < 5; t++) {
      const f = all5[t]; const stamp = ++_pairsStamp; let c = 0;
      for (let i = off + 2, end = off + rowBytes; i < end; i++) {
        const p = (f[i - 1] << 8) | f[i];
        if (seen[p] !== stamp) { seen[p] = stamp; c++; }
      }
      if (c < bestC) { bestC = c; bestT = t; }
    }
    raw.set(all5[bestT].subarray(off, off + rowBytes), off);
  }
  return raw;
}

function buildRowBrute(all5, height, rowBytes, dictSize, level, strat, hystBytes, raw) {
  let prevT = -1;
  for (let y = 0; y < height; y++) {
    const off = y * rowBytes;
    const before = raw.subarray(Math.max(0, off - dictSize), off);
    const opt = before.length ? { level, memLevel: 8, strategy: strat, dictionary: before, chunkSize: 2048 } : { level, memLevel: 8, strategy: strat, chunkSize: 2048 };
    let bestT = 0, bestScore = Infinity;
    for (let t = 0; t < 5; t++) {
      const sz = deflateSync(all5[t].subarray(off, off + rowBytes), opt).length + (prevT !== -1 && t !== prevT ? hystBytes : 0);
      if (sz < bestScore) { bestScore = sz; bestT = t; }
    }
    raw.set(all5[bestT].subarray(off, off + rowBytes), off);
    prevT = bestT;
  }
  return raw;
}

// Fast Pass 1 only: uniform strips at level 2/3 with 16KB dict (writes into scratch raw)
function buildStripCoarse(all5, height, rowBytes, stripH, strat, fastMode, raw) {
  const filters = new Uint8Array(height);
  const lv = fastMode ? 2 : 3;
  for (let y = 0; y < height; y += stripH) {
    const rows = Math.min(stripH, height - y);
    const off = y * rowBytes, len = rows * rowBytes;
    const before = raw.subarray(Math.max(0, off - 16384), off);
    const opt = before.length ? { level: lv, memLevel: 8, strategy: strat, dictionary: before, chunkSize: 8192 } : { level: lv, memLevel: 8, strategy: strat, chunkSize: 8192 };
    let bestT = 0, bestSz = Infinity;
    for (let t = 0; t < 5; t++) {
      const sz = deflateSync(all5[t].subarray(off, off + len), opt).length;
      if (sz < bestSz) { bestSz = sz; bestT = t; }
    }
    raw.set(all5[bestT].subarray(off, off + len), off);
    for (let r = 0; r < rows; r++) filters[y + r] = bestT;
  }
  return { filters, stripH, strat };
}

// Stage 2: Exact 1-row boundary snapping + pure-band filter re-pick (run ONLY on top strip winners!)
function refineStripBands(all5, height, rowBytes, raw, filters, stripH, strat) {
  function getBands() {
    const bands = [];
    for (let y = 0; y < height; ) {
      const f = filters[y];
      let y1 = y + 1;
      while (y1 < height && filters[y1] === f) y1++;
      bands.push({ y0: y, y1, f });
      y = y1;
    }
    return bands;
  }

  function snapBoundaries() {
    const bands = getBands();
    if (bands.length <= 1 || bands.length > 36) return;
    const skipTiny = bands.length > 24;
    for (let b = 0; b < bands.length - 1; b++) {
      const A = bands[b], B = bands[b + 1];
      if (skipTiny && A.y1 - A.y0 < 4 && B.y1 - B.y0 < 4) continue;
      const fA = A.f, fB = B.f, y = A.y1;
      const winHalf = Math.min(stripH, 36);
      const y0 = Math.max(A.y0, y - winHalf);
      const y1 = Math.min(B.y1, y + winHalf);
      const searchHalf = Math.min(winHalf - 1, (stripH >> 1) + 4);
      const lo = Math.max(y0 + 1, y - searchHalf);
      const hi = Math.min(y1 - 1, y + searchHalf);
      if (lo > hi) continue;

      const tmp = _scrTmp.subarray(0, (y1 - y0) * rowBytes);
      const before = raw.subarray(Math.max(0, y0 * rowBytes - 32768), y0 * rowBytes);
      const optC = before.length ? { level: 3, memLevel: 8, strategy: strat, dictionary: before } : { level: 3, memLevel: 8, strategy: strat };
      const optF = before.length ? { level: 4, memLevel: 8, strategy: strat, dictionary: before } : { level: 4, memLevel: 8, strategy: strat };

      const evalSp = (sp, opt) => {
        const lenA = (sp - y0) * rowBytes;
        const lenB = (y1 - sp) * rowBytes;
        if (lenA > 0) tmp.set(all5[fA].subarray(y0 * rowBytes, sp * rowBytes), 0);
        if (lenB > 0) tmp.set(all5[fB].subarray(sp * rowBytes, y1 * rowBytes), lenA);
        return deflateSync(tmp, opt).length;
      };

      let bestSp = y, bestSz = evalSp(y, optC);
      for (let sp = lo; sp <= hi; sp += 4) {
        const sz = evalSp(sp, optC);
        if (sz < bestSz) { bestSz = sz; bestSp = sp; }
      }
      bestSz = evalSp(bestSp, optF);
      const fineLo = Math.max(lo, bestSp - 3), fineHi = Math.min(hi, bestSp + 3);
      for (let sp = fineLo; sp <= fineHi; sp++) {
        if (sp === bestSp) continue;
        const sz = evalSp(sp, optF);
        if (sz < bestSz) { bestSz = sz; bestSp = sp; }
      }
      if (bestSp !== y) {
        A.y1 = bestSp; B.y0 = bestSp;
        if (bestSp > y0) raw.set(all5[fA].subarray(y0 * rowBytes, bestSp * rowBytes), y0 * rowBytes);
        if (y1 > bestSp) raw.set(all5[fB].subarray(bestSp * rowBytes, y1 * rowBytes), bestSp * rowBytes);
        for (let yy = y0; yy < bestSp; yy++) filters[yy] = fA;
        for (let yy = bestSp; yy < y1; yy++) filters[yy] = fB;
      }
    }
  }

  snapBoundaries();

  const bands = getBands();
  if (bands.length > 1 && bands.length <= 36) {
    let changed = false;
    for (let b = 0; b < bands.length; b++) {
      const B = bands[b];
      if (B.y1 - B.y0 > 200) continue;
      const y0 = Math.max(0, B.y0 - 8), y1 = Math.min(height, B.y1 + 8);
      const tmp = _scrTmp.subarray(0, (y1 - y0) * rowBytes);
      const before = raw.subarray(Math.max(0, y0 * rowBytes - 32768), y0 * rowBytes);
      const opt = before.length ? { level: 3, memLevel: 8, strategy: strat, dictionary: before } : { level: 3, memLevel: 8, strategy: strat };
      let bestF = B.f, bestSz = Infinity;
      for (let t = 0; t < 5; t++) {
        if (B.y0 > y0) tmp.set(raw.subarray(y0 * rowBytes, B.y0 * rowBytes), 0);
        tmp.set(all5[t].subarray(B.y0 * rowBytes, B.y1 * rowBytes), (B.y0 - y0) * rowBytes);
        if (y1 > B.y1) tmp.set(raw.subarray(B.y1 * rowBytes, y1 * rowBytes), (B.y1 - y0) * rowBytes);
        const sz = deflateSync(tmp, opt).length;
        if (sz < bestSz) { bestSz = sz; bestF = t; }
      }
      if (bestF !== B.f) {
        changed = true; B.f = bestF;
        raw.set(all5[bestF].subarray(B.y0 * rowBytes, B.y1 * rowBytes), B.y0 * rowBytes);
        for (let yy = B.y0; yy < B.y1; yy++) filters[yy] = bestF;
      }
    }
    if (changed) snapBoundaries();
  }
  return raw;
}

const RES_BIN16 = new Uint8Array(256);
for (let v = 0; v < 256; v++) {
  const s = v < 128 ? v : v - 256;
  let b;
  if (s === 0) b = 0;
  else if (s === 1) b = 1;
  else if (s === -1) b = 2;
  else if (s === 2) b = 3;
  else if (s === -2) b = 4;
  else if (s > 0 && s <= 4) b = 5;
  else if (s < 0 && s >= -4) b = 6;
  else if (s > 0 && s <= 8) b = 7;
  else if (s < 0 && s >= -8) b = 8;
  else if (s > 0 && s <= 16) b = 9;
  else if (s < 0 && s >= -16) b = 10;
  else if (s > 0 && s <= 32) b = 11;
  else if (s < 0 && s >= -32) b = 12;
  else if (s > 0 && s <= 64) b = 13;
  else if (s < 0 && s >= -64) b = 14;
  else b = 15;
  RES_BIN16[v] = b;
}

function extractContentTransitionSplits(raw, height, rowBytes) {
  if (height < 24) return [];
  const stride = rowBytes - 1;
  // Prefix sums of 16-bin signed residual histograms per row
  const pref = new Int32Array((height + 1) * 16);
  for (let y = 0; y < height; y++) {
    const pPrev = y * 16;
    const pCur = (y + 1) * 16;
    for (let b = 0; b < 16; b++) pref[pCur + b] = pref[pPrev + b];
    const off = y * rowBytes + 1;
    const end = off + stride;
    for (let i = off; i < end; i++) pref[pCur + RES_BIN16[raw[i]]]++;
  }
  const win = 8;
  const invNorm = 1 / (win * stride);
  const D = new Float64Array(height);
  let sumD = 0, sumD2 = 0, cntD = 0;
  for (let y = win; y <= height - win; y++) {
    const pA = (y - win) * 16;
    const pM = y * 16;
    const pB = (y + win) * 16;
    let l1 = 0;
    for (let b = 0; b < 16; b++) {
      const left = pref[pM + b] - pref[pA + b];
      const right = pref[pB + b] - pref[pM + b];
      const diff = left - right;
      l1 += diff < 0 ? -diff : diff;
    }
    const val = l1 * invNorm;
    D[y] = val;
    sumD += val;
    sumD2 += val * val;
    cntD++;
  }
  if (cntD === 0) return [];
  const meanD = sumD / cntD;
  const varD = Math.max(0, sumD2 / cntD - meanD * meanD);
  const thresh = Math.max(0.04, meanD + 1.5 * Math.sqrt(varD));

  const peaks = [];
  for (let y = win; y <= height - win; y++) {
    const v = D[y];
    if (v <= thresh) continue;
    let isPeak = true;
    const lo = Math.max(win, y - 12);
    const hi = Math.min(height - win, y + 12);
    for (let k = lo; k <= hi; k++) {
      if (k !== y && (D[k] > v || (D[k] === v && k < y))) { isPeak = false; break; }
    }
    if (isPeak) peaks.push({ y, v });
  }
  peaks.sort((a, b) => b.v - a.v || a.y - b.y);
  const out = [];
  const lim = Math.min(16, peaks.length);
  for (let i = 0; i < lim; i++) out.push(peaks[i].y * rowBytes);
  return out;
}

function buildBigEntFast(all5, height, rowBytes, bpp, raw) {
  const stride = rowBytes - 1;
  const W = new Float64Array(256), c256 = new Int32Array(256), bestC = new Int32Array(256);
  const hyst = 16 * Math.sqrt(bpp);
  let Wtot = 0, prevT = -1;
  for (let y = 0; y < height; y++) {
    const off = y * rowBytes, start = off + 1, end = off + rowBytes;
    const logTot = Math.log2(Wtot + stride + 128);
    let bestT = 0, bestScore = Infinity;
    for (let t = 0; t < 5; t++) {
      c256.fill(0);
      const f = all5[t];
      for (let i = start; i < end; i++) c256[f[i]]++;
      let ce = prevT !== -1 && t !== prevT ? hyst : 0;
      for (let b = 0; b < 256; b++) {
        const cb = c256[b];
        if (cb > 0) ce += cb * (logTot - Math.log2(W[b] + cb + 0.5));
      }
      if (ce < bestScore) { bestScore = ce; bestT = t; bestC.set(c256); }
    }
    raw.set(all5[bestT].subarray(off, off + rowBytes), off);
    prevT = bestT;
    for (let b = 0; b < 256; b++) W[b] = W[b] * 0.9375 + bestC[b];
    Wtot = Wtot * 0.9375 + stride;
  }
  return raw;
}

function rowSignedSum(buf, off, rowBytes) {
  let s = 0;
  for (let i = off + 1, end = off + rowBytes; i < end; i++) { const v = buf[i]; s += v < 128 ? v : 256 - v; }
  return s;
}

// Stage 3: 12-row local-search segment refinement + boundary snap (zero extra allocations)
function localSearchRefine(all5, height, rowBytes, raw, filters, segH, strat) {
  let changes = 0;
  const sums = new Int32Array(5);
  const order = new Int32Array(5);
  for (let y = 0; y < height; y += segH) {
    const yEnd = Math.min(height, y + segH);
    const y0 = Math.max(0, y - 8), y1 = Math.min(height, yEnd + 8);
    const sub = _scrTmp.subarray(0, (y1 - y0) * rowBytes);
    const before = raw.subarray(Math.max(0, y0 * rowBytes - 32768), y0 * rowBytes);
    const opt = before.length ? { level: 3, memLevel: 8, strategy: strat, dictionary: before, chunkSize: 8192 } : { level: 3, memLevel: 8, strategy: strat, chunkSize: 8192 };
    sub.set(raw.subarray(y0 * rowBytes, y1 * rowBytes), 0);
    const curSz = deflateSync(sub, opt).length;
    for (let t = 0; t < 5; t++) {
      let s = 0;
      for (let r = y; r < yEnd; r++) s += rowSignedSum(all5[t], r * rowBytes, rowBytes);
      sums[t] = s; order[t] = t;
    }
    for (let i = 1; i < 5; i++) {
      const ti = order[i], si = sums[ti]; let j = i - 1;
      while (j >= 0 && sums[order[j]] > si) { order[j + 1] = order[j]; j--; }
      order[j + 1] = ti;
    }
    let bestF = -1, bestSz = curSz - 2, tried = 0;
    for (let k = 0; k < 5 && tried < 2; k++) {
      const t = order[k];
      let allSame = true;
      for (let r = y; r < yEnd; r++) if (filters[r] !== t) { allSame = false; break; }
      if (allSame) continue;
      tried++;
      if (y > y0) sub.set(raw.subarray(y0 * rowBytes, y * rowBytes), 0);
      sub.set(all5[t].subarray(y * rowBytes, yEnd * rowBytes), (y - y0) * rowBytes);
      if (y1 > yEnd) sub.set(raw.subarray(yEnd * rowBytes, y1 * rowBytes), (yEnd - y0) * rowBytes);
      const sz = deflateSync(sub, opt).length;
      if (sz < bestSz) { bestSz = sz; bestF = t; }
    }
    if (bestF !== -1) {
      changes++;
      raw.set(all5[bestF].subarray(y * rowBytes, yEnd * rowBytes), y * rowBytes);
      for (let r = y; r < yEnd; r++) filters[r] = bestF;
    }
  }
  if (changes > 0) refineStripBands(all5, height, rowBytes, raw, filters, segH, strat);
  return changes;
}

// P5 (L8): Identical-row Up (2) override for non-constant rows (dist=1 zero-runs instead of dist=rowBytes)
function applyIdenticalRowUpOverride(all5, samples, width, height, bpp, rowBytes, raw, outRaw, requireNonConst) {
  const stride = width * bpp;
  let changed = false;
  for (let y = 1; y < height; y++) {
    const off = y * rowBytes;
    if (raw[off] === 2) continue;
    const o = y * stride, p = o - stride;
    let eq = true;
    for (let i = 0; i < stride; i++) {
      if (samples[o + i] !== samples[p + i]) { eq = false; break; }
    }
    if (!eq) continue;
    if (requireNonConst) {
      let trans = 0;
      for (let i = bpp; i < stride; i++) {
        if (samples[o + i] !== samples[o + i - bpp]) { trans = 1; break; }
      }
      if (trans === 0) continue;
    } else if (raw[off] === 0) {
      let anyNonZero = false;
      for (let i = 0; i < stride; i++) {
        if (samples[o + i] !== 0) { anyNonZero = true; break; }
      }
      if (!anyNonZero) continue;
    }
    if (!changed) { outRaw.set(raw); changed = true; }
    outRaw.set(all5[2].subarray(off, off + rowBytes), off);
  }
  return changed ? outRaw : null;
}

// Neon #2: 1-row boundary override at sharp horizontal edges without breaking filter bands
function apply1RowBoundaryOverride(all5, height, rowBytes, raw, outRaw) {
  let changed = false;
  for (let y = 1; y < height; y++) {
    const off = y * rowBytes, curF = raw[off];
    if (curF < 2) continue;
    const sCur = rowSignedSum(all5[curF], off, rowBytes);
    const s0 = rowSignedSum(all5[0], off, rowBytes);
    const s1 = rowSignedSum(all5[1], off, rowBytes);
    const bestLowF = s0 <= s1 ? 0 : 1, bestLowS = s0 <= s1 ? s0 : s1;
    if (sCur > 1.75 * bestLowS && sCur - bestLowS > 128) {
      if (!changed) { outRaw.set(raw); changed = true; }
      outRaw.set(all5[bestLowF].subarray(off, off + rowBytes), off);
    }
  }
  return changed ? outRaw : null;
}

// Neon #4: Alpha shadow-zone Sub (1) / Up (2) preference on ct=6
function applyAlphaShadowFilter(all5, rgba, width, height, rowBytes, raw, outRaw) {
  let changed = false;
  for (let y = 0; y < height; y++) {
    let op = 0, sh = 0;
    for (let x = 0, d = y * width * 4; x < width; x++, d += 4) {
      const a = rgba[d + 3];
      if (a === 255) { op++; break; }
      if (a > 0 && rgba[d] === 0 && rgba[d + 1] === 0 && rgba[d + 2] === 0) sh++;
    }
    if (op > 0 || sh <= 8) continue;
    const off = y * rowBytes;
    const s1 = rowSignedSum(all5[1], off, rowBytes);
    const s2 = rowSignedSum(all5[2], off, rowBytes);
    const bestF = s1 <= s2 ? 1 : 2;
    if (raw[off] !== bestF) {
      if (!changed) { outRaw.set(raw); changed = true; }
      outRaw.set(all5[bestF].subarray(off, off + rowBytes), off);
    }
  }
  return changed ? outRaw : null;
}

function extractFilterBandSplits(raw, height, rowBytes, bpp) {
  const fSmooth = new Uint8Array(height);
  for (let y = 0; y < height; y++) fSmooth[y] = raw[y * rowBytes];
  for (let y = 1; y < height - 1; y++) {
    if (fSmooth[y - 1] === fSmooth[y + 1] && fSmooth[y] !== fSmooth[y - 1]) fSmooth[y] = fSmooth[y - 1];
  }
  const bands = [];
  let y = 0;
  while (y < height) {
    const f = fSmooth[y];
    let y1 = y + 1;
    while (y1 < height && fSmooth[y1] === f) y1++;
    bands.push({ y0: y, y1, f });
    y = y1;
  }
  if (bands.length <= 1) return [];
  const minBand = bpp === 1 ? 10 : 8;
  const splits = [];
  if (bands.length <= 36) {
    for (let i = 1; i < bands.length; i++) {
      if (bands[i].y1 - bands[i].y0 >= minBand || bands[i - 1].y1 - bands[i - 1].y0 >= minBand) {
        splits.push(bands[i].y0 * rowBytes);
      }
    }
  } else {
    // For fine per-row filtered images (e.g., row-brute), still emit boundaries of substantial homogeneous bands
    for (let i = 1; i < bands.length; i++) {
      if (bands[i].y1 - bands[i].y0 >= minBand && bands[i - 1].y1 - bands[i - 1].y0 >= minBand) {
        splits.push(bands[i].y0 * rowBytes);
      }
    }
  }
  return splits;
}

function extractDualSeedSplits(raw, height, rowBytes, bpp, extraSeeds = null) {
  const a = extractFilterBandSplits(raw, height, rowBytes, bpp);
  const b = extractContentTransitionSplits(raw, height, rowBytes);
  const all = extraSeeds !== null && extraSeeds.length > 0 ? a.concat(b, extraSeeds) : a.concat(b);
  if (all.length === 0) return null;
  all.sort((x, y) => x - y);
  const minGap = 6 * rowBytes;
  const merged = [];
  for (let i = 0; i < all.length; i++) {
    const pos = all[i];
    if (pos < minGap || pos > (height - 6) * rowBytes) continue;
    if (merged.length === 0 || pos - merged[merged.length - 1] >= minGap) merged.push(pos);
  }
  return merged.length > 0 ? merged : null;
}

// ============================================================================
// 4B. V4-A: Multi-Scanline Superstring Palettes (Color-Invariant K=4 & Paired K=2)
// ============================================================================

let _db4Cycles = null;
function getDB4Cycles() {
  if (_db4Cycles !== null) return _db4Cycles;
  const res = [];
  const used = new Uint8Array(16);
  const seq = [0, 0, 0, 0];
  used[0] = 1;
  function dfs(depth, cur3) {
    if (depth === 16) {
      if (cur3 === 0) res.push(seq.slice(0, 16));
      return;
    }
    for (let bit = 0; bit < 2; bit++) {
      const e = (cur3 << 1) | bit;
      if (!used[e]) {
        used[e] = 1;
        seq.push(bit);
        dfs(depth + 1, e & 7);
        seq.pop();
        used[e] = 0;
      }
    }
  }
  dfs(1, 0);
  _db4Cycles = res;
  return res;
}

function buildPlteTrnsFromPal(colours, pal) {
  const P = pal.length;
  const plte = new Uint8Array(P * 3);
  let trnsLen = 0;
  for (let i = 0; i < P; i++) {
    const c = colours[pal[i]];
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) trnsLen = i + 1;
  }
  let trns = null;
  if (trnsLen > 0) {
    trns = new Uint8Array(trnsLen);
    for (let i = 0; i < trnsLen; i++) trns[i] = colours[pal[i]].a;
  }
  const oh = 12 + plte.length + (trns !== null ? 12 + trns.length : 0);
  return { plte, trns, oh };
}

function buildColorInvK4Cand(pix, colours, width, height, nPairsLimit, rawOut) {
  const numCols = colours.length;
  const rb = width + 1;
  const samePrev = new Uint8Array(height);
  const rowIsConst = new Uint8Array(height);
  for (let y = 0; y < height; y++) {
    const o = y * width;
    let isC = 1;
    const c0 = pix[o];
    for (let x = 1; x < width; x++) if (pix[o + x] !== c0) { isC = 0; break; }
    rowIsConst[y] = isC;
    if (y > 0) {
      const p = o - width;
      let eq = 1;
      for (let x = 0; x < width; x++) if (pix[o + x] !== pix[p + x]) { eq = 0; break; }
      samePrev[y] = eq;
    }
  }

  const colCnt = new Int32Array(numCols);
  for (let i = 0; i < pix.length; i++) colCnt[pix[i]]++;

  const pairScore = new Map();
  let totalHTrans = 0;
  for (let y = 0; y < height; y++) {
    const o = y * width;
    for (let x = 1; x < width; x++) {
      const a = pix[o + x - 1], b = pix[o + x];
      if (a !== b) {
        totalHTrans++;
        const hb = (colCnt[a] > colCnt[b] || (colCnt[a] === colCnt[b] && a < b)) ? a : b;
        const st = hb === a ? b : a;
        const pk = (hb << 8) | st;
        pairScore.set(pk, (pairScore.get(pk) || 0) + 1);
      }
    }
  }
  if (totalHTrans < 200 || pairScore.size === 0) return null;

  const maxFit = Math.floor((256 - numCols - 16) / 19);
  if (maxFit < 2) return null;
  const limit = Math.min(maxFit, nPairsLimit);
  const topPairs = [...pairScore.entries()]
    .sort((a, b) => b[1] - a[1] || a[0] - b[0])
    .filter((x) => x[1] >= Math.max(20, totalHTrans * 0.008))
    .slice(0, limit);
  if (topPairs.length < 2) return null;

  const pairSet = new Set(topPairs.map((x) => x[0]));
  const satToPair = new Map();
  for (let i = 0; i < topPairs.length; i++) {
    const pk = topPairs[i][0];
    const st = pk & 255;
    if (!satToPair.has(st)) satToPair.set(st, pk);
  }

  // Group contiguous non-identical rows into chunks of size <= 4
  const groups = [];
  for (let y = 0; y < height; ) {
    if (y > 0 && samePrev[y]) { groups.push({ type: 0, y }); y++; continue; }
    const rows = [y];
    let yy = y + 1;
    while (rows.length < 4 && yy < height && !samePrev[yy]) { rows.push(yy); yy++; }
    groups.push({ type: 1, rows });
    y = yy;
  }

  // Compute 4-bit mask transition histogram to select optimal DB4 sequence for Sub
  const maskTrans = new Int32Array(256);
  for (let gi = 0; gi < groups.length; gi++) {
    const g = groups[gi];
    if (g.type !== 1 || g.rows.length < 2) continue;
    const L = g.rows.length;
    let prevM = 0;
    for (let x = 0; x < width; x++) {
      let c0 = pix[g.rows[0] * width + x], c1 = -1, ok2 = true;
      for (let j = 1; j < L; j++) {
        const c = pix[g.rows[j] * width + x];
        if (c === c0) continue;
        if (c1 === -1 || c1 === c) c1 = c;
        else { ok2 = false; break; }
      }
      if (!ok2) { prevM = 0; continue; }
      let m = 0;
      if (c1 === -1) {
        m = satToPair.has(c0) ? (((1 << L) - 1) << (4 - L)) : 0;
      } else {
        const hb = (colCnt[c0] > colCnt[c1] || (colCnt[c0] === colCnt[c1] && c0 < c1)) ? c0 : c1;
        const st = hb === c0 ? c1 : c0;
        if (!pairSet.has((hb << 8) | st)) { prevM = 0; continue; }
        for (let j = 0; j < L; j++) m = (m << 1) | (pix[g.rows[j] * width + x] === hb ? 0 : 1);
        m <<= (4 - L);
      }
      if (m !== prevM) maskTrans[prevM * 16 + m]++;
      prevM = m;
    }
  }

  const cycles = getDB4Cycles();
  let bestSeq = null, bestH = 1e18;
  const m2oTmp = new Int32Array(16);
  const dCnt = new Int32Array(32);
  const linTmp = new Uint8Array(19);
  for (let ci = 0; ci < cycles.length; ci++) {
    const cyc = cycles[ci];
    for (let rot = 0; rot < 16; rot++) {
      for (let i = 0; i < 19; i++) linTmp[i] = cyc[(rot + i) & 15];
      for (let i = 0; i < 16; i++) {
        m2oTmp[(linTmp[i] << 3) | (linTmp[i + 1] << 2) | (linTmp[i + 2] << 1) | linTmp[i + 3]] = i;
      }
      dCnt.fill(0);
      let tot = 0;
      for (let a = 0; a < 16; a++) {
        const oa = m2oTmp[a];
        const baseA = a * 16;
        for (let b = 0; b < 16; b++) {
          const c = maskTrans[baseA + b];
          if (c > 0) { dCnt[(m2oTmp[b] - oa + 16) & 31] += c; tot += c; }
        }
      }
      let H = 0;
      if (tot > 0) {
        const invT = 1 / tot;
        for (let d = 0; d < 32; d++) if (dCnt[d] > 0) H -= dCnt[d] * Math.log2(dCnt[d] * invT);
      }
      if (H < bestH) { bestH = H; bestSeq = Uint8Array.from(linTmp); }
    }
  }
  const m2o = new Int32Array(16);
  for (let i = 0; i < 16; i++) {
    m2o[(bestSeq[i] << 3) | (bestSeq[i + 1] << 2) | (bestSeq[i + 2] << 1) | bestSeq[i + 3]] = i;
  }

  const pal = [];
  const pairBase = new Map();
  for (let i = 0; i < topPairs.length; i++) {
    const pk = topPairs[i][0];
    const hb = pk >> 8, st = pk & 255;
    pairBase.set(pk, pal.length);
    for (let j = 0; j < 19; j++) pal.push(bestSeq[j] ? st : hb);
  }
  const constSlot = new Int32Array(numCols).fill(-1);
  for (let i = 0; i < topPairs.length; i++) {
    const pk = topPairs[i][0];
    const hb = pk >> 8, st = pk & 255;
    if (constSlot[hb] < 0) constSlot[hb] = pairBase.get(pk) + m2o[0];
    if (constSlot[st] < 0) constSlot[st] = pairBase.get(pk) + m2o[15];
  }
  const colsByFreq = [];
  for (let c = 0; c < numCols; c++) colsByFreq.push(c);
  colsByFreq.sort((a, b) => colCnt[b] - colCnt[a] || a - b);
  for (let i = 0; i < numCols; i++) {
    const c = colsByFreq[i];
    if (constSlot[c] < 0 && colCnt[c] > 1000 && pal.length + 4 + (numCols - i) <= 256) {
      constSlot[c] = pal.length;
      for (let j = 0; j < 4; j++) pal.push(c);
    }
  }
  const colSlot = new Int32Array(numCols).fill(-1);
  for (let i = 0; i < pal.length; i++) if (colSlot[pal[i]] < 0) colSlot[pal[i]] = i;
  for (let c = 0; c < numCols; c++) {
    if (colSlot[c] < 0) {
      if (pal.length >= 256) return null;
      colSlot[c] = pal.length;
      pal.push(c);
    }
  }

  const idx = new Uint8Array(width * height);
  const colPair = new Int32Array(width);
  const colMask = new Int32Array(width);
  const hubLast = new Int32Array(numCols);
  let packedCount = 0;
  let prevWasPacked = false;

  for (let gi = 0; gi < groups.length; gi++) {
    const g = groups[gi];
    if (g.type === 0) {
      const yy = g.y;
      if (!rowIsConst[yy] || prevWasPacked) {
        rawOut[yy * rb] = 2;
        rawOut.fill(0, yy * rb + 1, (yy + 1) * rb);
        idx.set(idx.subarray((yy - 1) * width, yy * width), yy * width);
      } else {
        rawOut[yy * rb] = 0;
        const s = colSlot[pix[yy * width]];
        idx.fill(s, yy * width, (yy + 1) * width);
        rawOut.fill(s, yy * rb + 1, (yy + 1) * rb);
      }
      continue;
    }
    const L = g.rows.length;
    const y0 = g.rows[0];
    if (L === 1) {
      rawOut[y0 * rb] = 0;
      const ro = y0 * width, wo = y0 * rb + 1;
      for (let x = 0; x < width; x++) { const s = colSlot[pix[ro + x]]; idx[ro + x] = s; rawOut[wo + x] = s; }
      prevWasPacked = false;
      continue;
    }
    colPair.fill(-1);
    colMask.fill(-1);
    let nonConst = 0, covered = 0;
    for (let x = 0; x < width; x++) {
      const c0 = pix[y0 * width + x];
      let c1 = -1, ok2 = true;
      for (let j = 1; j < L; j++) {
        const c = pix[g.rows[j] * width + x];
        if (c === c0) continue;
        if (c1 === -1 || c1 === c) c1 = c;
        else { ok2 = false; break; }
      }
      if (c1 === -1) {
        const spk = satToPair.get(c0);
        if (spk !== undefined) { colPair[x] = spk; colMask[x] = ((1 << L) - 1) << (4 - L); }
      } else {
        nonConst++;
        if (ok2) {
          let pk = (c0 << 8) | c1, hb = c0;
          if (!pairBase.has(pk)) { pk = (c1 << 8) | c0; hb = c1; }
          if (pairBase.has(pk)) {
            let m = 0;
            for (let j = 0; j < L; j++) m = (m << 1) | (pix[g.rows[j] * width + x] === hb ? 0 : 1);
            m <<= (4 - L);
            colPair[x] = pk; colMask[x] = m; covered++;
          }
        }
      }
    }
    if (nonConst === 0 || covered < nonConst * 0.65) {
      for (let j = 0; j < L; j++) {
        const yy = g.rows[j];
        rawOut[yy * rb] = 0;
        const ro = yy * width, wo = yy * rb + 1;
        for (let x = 0; x < width; x++) { const s = colSlot[pix[ro + x]]; idx[ro + x] = s; rawOut[wo + x] = s; }
      }
      prevWasPacked = false;
      continue;
    }
    packedCount += L;
    prevWasPacked = true;
    hubLast.fill(-1);
    for (let x = 0; x < width; x++) {
      if (colPair[x] >= 0 && hubLast[colPair[x] >> 8] < 0) hubLast[colPair[x] >> 8] = colPair[x];
    }
    for (let x = 0; x < width; x++) {
      if (colPair[x] >= 0) {
        hubLast[colPair[x] >> 8] = colPair[x];
      } else {
        const c0 = pix[y0 * width + x];
        let allS = true;
        for (let j = 1; j < L; j++) if (pix[g.rows[j] * width + x] !== c0) { allS = false; break; }
        if (allS && hubLast[c0] >= 0) { colPair[x] = hubLast[c0]; colMask[x] = 0; }
      }
    }
    rawOut[y0 * rb] = 1;
    for (let j = 1; j < L; j++) rawOut[g.rows[j] * rb] = 2;
    for (let x = 0; x < width; x++) {
      let p = -1;
      if (colPair[x] >= 0) {
        p = pairBase.get(colPair[x]) + m2o[colMask[x]];
      } else {
        const c0 = pix[y0 * width + x];
        let allS = true;
        for (let j = 1; j < L; j++) if (pix[g.rows[j] * width + x] !== c0) { allS = false; break; }
        if (allS && constSlot[c0] >= 0) p = constSlot[c0];
      }
      if (p >= 0) {
        idx[y0 * width + x] = p;
        for (let j = 1; j < L; j++) {
          const yj = g.rows[j];
          idx[yj * width + x] = p + j;
          rawOut[yj * rb + 1 + x] = 1;
        }
      } else {
        let prev = colSlot[pix[y0 * width + x]];
        idx[y0 * width + x] = prev;
        for (let j = 1; j < L; j++) {
          const yj = g.rows[j];
          const c = pix[yj * width + x];
          const nxt = (prev + 1 < pal.length && pal[prev + 1] === c) ? prev + 1 : colSlot[c];
          idx[yj * width + x] = nxt;
          rawOut[yj * rb + 1 + x] = (nxt - prev) & 255;
          prev = nxt;
        }
      }
      rawOut[y0 * rb + 1 + x] = (idx[y0 * width + x] - (x > 0 ? idx[y0 * width + x - 1] : 0)) & 255;
    }
  }
  if (packedCount < 16) return null;
  const { plte, trns, oh } = buildPlteTrnsFromPal(colours, pal);
  return { form: { colourType: 3, bpp: 1, samples: null, plte, trns, isPalette: true }, oh };
}

function buildPairedK2Cand(pix, colours, width, height, phase, adaptive, rawOut) {
  const numCols = colours.length;
  const rb = width + 1;
  const samePrev = new Uint8Array(height);
  const rowIsConst = new Uint8Array(height);
  for (let y = 0; y < height; y++) {
    const o = y * width;
    let isC = 1;
    const c0 = pix[o];
    for (let x = 1; x < width; x++) if (pix[o + x] !== c0) { isC = 0; break; }
    rowIsConst[y] = isC;
    if (y > 0) {
      const p = o - width;
      let eq = 1;
      for (let x = 0; x < width; x++) if (pix[o + x] !== pix[p + x]) { eq = 0; break; }
      samePrev[y] = eq;
    }
  }

  // Build pair schedule
  const sched = [];
  let y = 0;
  if (!adaptive && phase === 1) { sched.push({ type: 1, y: 0 }); y = 1; }
  while (y < height) {
    if (adaptive && y > 0 && samePrev[y]) { sched.push({ type: 0, y }); y++; continue; }
    if (y + 1 < height) {
      if (samePrev[y + 1]) {
        sched.push({ type: 1, y });
        sched.push({ type: 0, y: y + 1 });
        y += 2;
        continue;
      }
      sched.push({ type: 2, y });
      y += 2;
      continue;
    }
    sched.push({ type: 1, y });
    y++;
  }

  const pairCnt = new Map();
  let numPairsSched = 0;
  for (let si = 0; si < sched.length; si++) {
    if (sched[si].type !== 2) continue;
    numPairsSched++;
    const yy = sched[si].y;
    const o0 = yy * width, o1 = (yy + 1) * width;
    for (let x = 0; x < width; x++) {
      const pk = (pix[o0 + x] << 8) | pix[o1 + x];
      pairCnt.set(pk, (pairCnt.get(pk) || 0) + 1);
    }
  }
  if (numPairsSched < 8 || pairCnt.size === 0) return null;

  const sortedPairs = [...pairCnt.entries()].sort((a, b) => b[1] - a[1] || a[0] - b[0]);
  const pal = [];
  const present = new Uint8Array(numCols);
  let nPres = 0;
  const addC = (c) => { pal.push(c); if (!present[c]) { present[c] = 1; nPres++; } };
  const remSet = new Set(sortedPairs.map((x) => x[0]));
  while (remSet.size > 0) {
    const miss = numCols - nPres;
    if (pal.length + miss >= 256) break;
    const last = pal.length > 0 ? pal[pal.length - 1] : -1;
    let picked = -1;
    if (last >= 0) {
      for (let i = 0; i < sortedPairs.length; i++) {
        const pk = sortedPairs[i][0];
        if (!remSet.has(pk) || (pk >> 8) !== last) continue;
        const b = pk & 255;
        if (pal.length + 1 + (miss - (present[b] ? 0 : 1)) <= 256) { picked = pk; break; }
      }
    }
    if (picked !== -1) {
      addC(picked & 255);
      remSet.delete(picked);
      if (pal.length >= 2) remSet.delete((pal[pal.length - 2] << 8) | pal[pal.length - 1]);
    } else {
      for (let i = 0; i < sortedPairs.length; i++) {
        const pk = sortedPairs[i][0];
        if (!remSet.has(pk)) continue;
        const a = pk >> 8, b = pk & 255;
        const nm = miss - (present[a] ? 0 : 1) - (present[b] || b === a ? 0 : 1);
        if (pal.length + 2 + nm <= 256) { picked = pk; break; }
      }
      if (picked === -1) break;
      addC(picked >> 8);
      addC(picked & 255);
      remSet.delete(picked);
      if (pal.length >= 3) remSet.delete((pal[pal.length - 3] << 8) | pal[pal.length - 2]);
    }
  }
  for (let c = 0; c < numCols; c++) {
    if (!present[c]) {
      if (pal.length >= 256) return null;
      addC(c);
    }
  }

  const pairIdx = new Int32Array(65536).fill(-1);
  const lim = pal.length === 256 ? 256 : pal.length - 1;
  for (let i = 0; i < lim; i++) {
    const pk = (pal[i] << 8) | pal[(i + 1) & 255];
    if (pairIdx[pk] < 0) pairIdx[pk] = i;
  }
  const colSlot = new Int32Array(numCols).fill(-1);
  for (let i = 0; i < pal.length; i++) if (colSlot[pal[i]] < 0) colSlot[pal[i]] = i;

  const idx = new Uint8Array(width * height);
  let prevWasF0Const = false;
  for (let si = 0; si < sched.length; si++) {
    const s = sched[si];
    if (s.type === 0) {
      const yy = s.y;
      if (!rowIsConst[yy] || !prevWasF0Const) {
        rawOut[yy * rb] = 2;
        rawOut.fill(0, yy * rb + 1, (yy + 1) * rb);
        idx.set(idx.subarray((yy - 1) * width, yy * width), yy * width);
        prevWasF0Const = false;
      } else {
        rawOut[yy * rb] = 0;
        const sl = colSlot[pix[yy * width]];
        idx.fill(sl, yy * width, (yy + 1) * width);
        rawOut.fill(sl, yy * rb + 1, (yy + 1) * rb);
        prevWasF0Const = true;
      }
    } else if (s.type === 1) {
      const yy = s.y, ro = yy * width, wo = yy * rb + 1;
      rawOut[yy * rb] = 0;
      for (let x = 0; x < width; x++) { const sl = colSlot[pix[ro + x]]; idx[ro + x] = sl; rawOut[wo + x] = sl; }
      prevWasF0Const = rowIsConst[yy] === 1;
    } else {
      const yy = s.y, o0 = yy * width, o1 = (yy + 1) * width;
      let cov = 0;
      for (let x = 0; x < width; x++) if (pairIdx[(pix[o0 + x] << 8) | pix[o1 + x]] >= 0) cov++;
      if (cov < width * 0.90) {
        for (let j = 0; j < 2; j++) {
          const r = yy + j, ro = r * width, wo = r * rb + 1;
          rawOut[r * rb] = 0;
          for (let x = 0; x < width; x++) { const sl = colSlot[pix[ro + x]]; idx[ro + x] = sl; rawOut[wo + x] = sl; }
        }
        prevWasF0Const = rowIsConst[yy + 1] === 1;
      } else {
        rawOut[yy * rb] = 0;
        rawOut[(yy + 1) * rb] = 2;
        const w0 = yy * rb + 1, w1 = (yy + 1) * rb + 1;
        for (let x = 0; x < width; x++) {
          const pk = (pix[o0 + x] << 8) | pix[o1 + x];
          const pi = pairIdx[pk];
          if (pi >= 0) {
            idx[o0 + x] = pi; rawOut[w0 + x] = pi;
            idx[o1 + x] = (pi + 1) & 255; rawOut[w1 + x] = 1;
          } else {
            const s0 = colSlot[pix[o0 + x]], s1 = colSlot[pix[o1 + x]];
            idx[o0 + x] = s0; rawOut[w0 + x] = s0;
            idx[o1 + x] = s1; rawOut[w1 + x] = (s1 - s0) & 255;
          }
        }
        prevWasF0Const = false;
      }
    }
  }
  const { plte, trns, oh } = buildPlteTrnsFromPal(colours, pal);
  return { form: { colourType: 3, bpp: 1, samples: null, plte, trns, isPalette: true }, oh };
}

// ============================================================================
// 5. Image Compression Orchestrator (Fast Screening + Deterministic Budget)
// ============================================================================

function chunkOverhead(form) {
  return (form.plte !== null ? 12 + form.plte.length : 0) + (form.trns !== null ? 12 + form.trns.length : 0);
}

function screenImage(rgba, width, height) {
  const forms = buildForms(rgba, width, height);
  const topCands = [];
  let bestF0Cand = null;
  let lastForm = null;
  let lastAll5 = null;

  function sameFilterArr(a, b) {
    if (a.length !== b.length) return false;
    for (let y = 0; y < a.length; y++) if (a[y] !== b[y]) return false;
    return true;
  }

  function consider(form, filters, oh, scrBytes, prebuiltRaw = null) {
    if (prebuiltRaw === null) {
      for (let i = 0; i < topCands.length; i++) {
        if (topCands[i].prebuiltRaw === null && topCands[i].form === form && sameFilterArr(topCands[i].filters, filters)) {
          if (scrBytes < topCands[i].scrBytes) {
            topCands[i] = { form, filters, oh, scrBytes, prebuiltRaw: null };
            topCands.sort((a, b) => a.scrBytes - b.scrBytes);
          }
          return;
        }
      }
    }
    if (topCands.length < 4 || scrBytes < topCands[topCands.length - 1].scrBytes) {
      const savedRaw = prebuiltRaw !== null ? new Uint8Array(prebuiltRaw) : null;
      topCands.push({ form, filters, oh, scrBytes, prebuiltRaw: savedRaw });
      topCands.sort((a, b) => a.scrBytes - b.scrBytes);
      if (topCands.length > 4) topCands.pop();
    }
  }

  for (let fi = 0; fi < forms.length; fi++) {
    const form = forms[fi];
    const oh = chunkOverhead(form);
    const rowBytes = width * form.bpp + 1;
    const total = height * rowBytes;
    ensureScratchRaw(total);
    const rawA = _scrRawA.subarray(0, total);
    const rawB = _scrRawB.subarray(0, total);

    if (form.isPalette) {
      const all5 = precomputeAll5Filters(form.samples, width, height, 1);
      lastForm = form; lastAll5 = all5;
      const flts = form.tryAdaptive ? (form.greyPal ? [0, 1, 2] : [0, 1, 2, 3, 4]) : [0, 1];
      for (let ti = 0; ti < flts.length; ti++) {
        const t = flts[ti];
        const z = deflateSync(all5[t], { level: 5, memLevel: 8 });
        const sc = z.length + oh;
        const fArr = makeUniformFilters(height, t);
        if (t === 0 && (bestF0Cand === null || sc < bestF0Cand.scrBytes)) bestF0Cand = { form, filters: fArr, oh, scrBytes: sc };
        consider(form, fArr, oh, sc);
      }
      if (form.tryAdaptive) {
        buildMinsum(all5, height, rowBytes, rawA);
        consider(form, extractFilters(rawA, height, rowBytes), oh, deflateSync(rawA, { level: 5, memLevel: 8 }).length + oh);
        if (!form.greyPal) {
          buildPairs(all5, height, rowBytes, rawA);
          consider(form, extractFilters(rawA, height, rowBytes), oh, deflateSync(rawA, { level: 5, memLevel: 8 }).length + oh);
        }
      }
      if (topCands.length > 0 && topCands[0].form === form) {
        assembleFromAll5(all5, topCands[0].filters, height, rowBytes, rawA);
        const upOv = applyIdenticalRowUpOverride(all5, form.samples, width, height, 1, rowBytes, rawA, rawB, true);
        if (upOv !== null) {
          consider(form, extractFilters(upOv, height, rowBytes), oh, deflateSync(upOv, { level: 5, memLevel: 8 }).length + oh);
        }
      }
      continue;
    }

    const all5 = precomputeAll5Filters(form.samples, width, height, form.bpp);
    lastForm = form; lastAll5 = all5;
    let f0Score = Infinity;
    let bestFastScore = Infinity;
    const f0Probe = deflateSync(all5[0], { level: 5, memLevel: 8 }).length + oh;
    f0Score = f0Probe;
    bestFastScore = f0Probe;
    const f0Arr = makeUniformFilters(height, 0);
    if (bestF0Cand === null || f0Probe < bestF0Cand.scrBytes) bestF0Cand = { form, filters: f0Arr, oh, scrBytes: f0Probe };
    consider(form, f0Arr, oh, f0Probe);
    const scrLv = f0Probe > 600000 ? 3 : (f0Probe > 280000 ? 4 : 5);
    let f4Def = Infinity;
    for (let t = 1; t < 5; t++) {
      const z = deflateSync(all5[t], { level: scrLv, memLevel: 8 });
      const sc = z.length + oh;
      if (t === 4) f4Def = sc;
      if (sc < bestFastScore) bestFastScore = sc;
      consider(form, makeUniformFilters(height, t), oh, sc);
    }
    const f4Flt = deflateSync(all5[4], { level: scrLv, memLevel: 8, strategy: ZC.Z_FILTERED }).length + oh;
    const scrStrat = (f4Flt < f4Def && f4Flt <= bestFastScore * 1.02) ? ZC.Z_FILTERED : ZC.Z_DEFAULT_STRATEGY;
    if (f4Flt < bestFastScore) { bestFastScore = f4Flt; consider(form, makeUniformFilters(height, 4), oh, f4Flt); }
    const scrOpt = { level: scrLv, memLevel: 8, strategy: scrStrat };

    buildMinsum(all5, height, rowBytes, rawA);
    const minsumScore = deflateSync(rawA, scrOpt).length + oh;
    if (minsumScore < bestFastScore) bestFastScore = minsumScore;
    consider(form, extractFilters(rawA, height, rowBytes), oh, minsumScore);

    buildPairs(all5, height, rowBytes, rawA);
    const pairsScore = deflateSync(rawA, scrOpt).length + oh;
    if (pairsScore < bestFastScore) bestFastScore = pairsScore;
    consider(form, extractFilters(rawA, height, rowBytes), oh, pairsScore);

    const isHugePhoto = bestFastScore > 260000;
    const isExtremePhoto = bestFastScore > 450000;
    const isUltraPhoto = bestFastScore > 600000;

    const trailingFar = topCands.length > 0 && topCands[0].form !== form && topCands[0].scrBytes + 1200 < bestFastScore;

    if (!isHugePhoto && !trailingFar && (form.bpp >= 3 || f0Probe > 60000)) {
      buildBigEntFast(all5, height, rowBytes, form.bpp, rawA);
      const beScore = deflateSync(rawA, scrOpt).length + oh;
      if (beScore < bestFastScore) bestFastScore = beScore;
      consider(form, extractFilters(rawA, height, rowBytes), oh, beScore);
    }

    if (form.bpp <= 2 && !trailingFar) {
      const brLv = f0Probe <= 35000 ? 3 : 4;
      const brDict = f0Probe <= 35000 ? 16384 : 32768;
      buildRowBrute(all5, height, rowBytes, brDict, brLv, ZC.Z_DEFAULT_STRATEGY, 3, rawA);
      const b1Score = deflateSync(rawA, scrOpt).length + oh;
      if (b1Score < bestFastScore) bestFastScore = b1Score;
      consider(form, extractFilters(rawA, height, rowBytes), oh, b1Score);
    }

    const stripSizes = (isUltraPhoto || trailingFar) ? []
      : (isExtremePhoto ? [32, 64]
        : (isHugePhoto ? [24, 48]
          : (form.bpp >= 3
              ? (f0Score < pairsScore ? [16, 24, 32, 48] : [24, 32, 48])
              : (f0Score < pairsScore ? [24, 32, 48, 64] : [24, 32, 48]))));
    const coarseStrips = [];
    for (let si = 0; si < stripSizes.length; si++) {
      const st = buildStripCoarse(all5, height, rowBytes, stripSizes[si], scrStrat, isHugePhoto, rawA);
      let dup = false;
      for (let pi = 0; pi < coarseStrips.length; pi++) {
        if (sameFilterArr(coarseStrips[pi].filters, st.filters)) { dup = true; break; }
      }
      if (dup) continue;
      const z = deflateSync(rawA, scrOpt);
      coarseStrips.push({ ...st, score: z.length + oh });
    }
    coarseStrips.sort((a, b) => a.score - b.score);

    const maxRefine = 1;
    const refineGate = form.bpp <= 2 ? 1.02 : 1.05;
    for (let ri = 0; ri < Math.min(maxRefine, coarseStrips.length); ri++) {
      if (ri > 0 && coarseStrips[ri].score > coarseStrips[0].score * 1.03) break;
      if (coarseStrips[ri].score > bestFastScore * refineGate) break;
      const cs = coarseStrips[ri];
      if (isUltraPhoto) { consider(form, cs.filters, oh, cs.score); continue; }
      if (isExtremePhoto) {
        let nBands = 1;
        for (let y = 1; y < height; y++) if (cs.filters[y] !== cs.filters[y - 1]) nBands++;
        if (nBands > 12) { consider(form, cs.filters, oh, cs.score); continue; }
      }
      const fCopy = cs.filters.slice();
      assembleFromAll5(all5, fCopy, height, rowBytes, rawA);
      refineStripBands(all5, height, rowBytes, rawA, fCopy, cs.stripH, cs.strat);
      const z = deflateSync(rawA, scrOpt);
      consider(form, fCopy, oh, z.length + oh);
    }

    if (topCands.length > 0 && topCands[0].form === form) {
      // EXP-3: run segment local search on small winners too (was gated to
      // bpp>=3 or score>50000; bpp<=2 small winners never got it).
      if (bestFastScore <= 150000) {
        const fLS = topCands[0].filters.slice();
        assembleFromAll5(all5, fLS, height, rowBytes, rawA);
        const segH = 12;
        if (localSearchRefine(all5, height, rowBytes, rawA, fLS, segH, scrStrat) > 0) {
          consider(form, fLS, oh, deflateSync(rawA, scrOpt).length + oh);
        }
      }
      if (!isExtremePhoto) {
        assembleFromAll5(all5, topCands[0].filters, height, rowBytes, rawA);
        const ov = apply1RowBoundaryOverride(all5, height, rowBytes, rawA, rawB);
        if (ov !== null) consider(form, extractFilters(ov, height, rowBytes), oh, deflateSync(ov, scrOpt).length + oh);
        if (form.colourType === 6) {
          assembleFromAll5(all5, topCands[0].filters, height, rowBytes, rawA);
          const sh = applyAlphaShadowFilter(all5, rgba, width, height, rowBytes, rawA, rawB);
          if (sh !== null) consider(form, extractFilters(sh, height, rowBytes), oh, deflateSync(sh, scrOpt).length + oh);
        }
      }
    }
  }

  // V4-A: Multi-Scanline Superstring Palettes (Color-Invariant K=4 & Paired K=2) for flat palette images
  if (forms.length > 0 && forms[0].isPalette && !forms[0].greyPal && forms[0].palColours &&
      forms[0].palColours.length >= 3 && forms[0].palColours.length <= 64 && height >= 32 &&
      topCands.length > 0 && topCands[0].scrBytes < 120000) {
    const f0Form = forms[0];
    const total1 = height * (width + 1);
    ensureScratchRaw(total1);
    const rawTmp = _scrRawA.subarray(0, total1);
    const k4Limits = [8, 10];
    for (let ki = 0; ki < k4Limits.length; ki++) {
      const c4 = buildColorInvK4Cand(f0Form.samples, f0Form.palColours, width, height, k4Limits[ki], rawTmp);
      if (c4 !== null) {
        const sc = deflateSync(rawTmp, { level: 5, memLevel: 8 }).length + c4.oh;
        consider(c4.form, null, c4.oh, sc, rawTmp);
      }
    }
    const k2Configs = [[0, false], [1, false], [0, true]];
    for (let ki = 0; ki < k2Configs.length; ki++) {
      const c2 = buildPairedK2Cand(f0Form.samples, f0Form.palColours, width, height, k2Configs[ki][0], k2Configs[ki][1], rawTmp);
      if (c2 !== null) {
        const sc = deflateSync(rawTmp, { level: 5, memLevel: 8 }).length + c2.oh;
        consider(c2.form, null, c2.oh, sc, rawTmp);
      }
    }
  }

  if (bestF0Cand !== null && bestF0Cand.scrBytes <= topCands[0].scrBytes * 1.05) {
    let hasF0 = false;
    for (let i = 0; i < topCands.length; i++) {
      if (topCands[i].prebuiltRaw === null && topCands[i].form === bestF0Cand.form && sameFilterArr(topCands[i].filters, bestF0Cand.filters)) hasF0 = true;
    }
    if (!hasF0) topCands.push({ ...bestF0Cand, prebuiltRaw: null });
  }

  function buildCandRawInto(cand, out) {
    if (cand.prebuiltRaw !== null) {
      out.set(cand.prebuiltRaw);
      return out;
    }
    const rb = width * cand.form.bpp + 1;
    if (cand.form === lastForm && lastAll5 !== null) {
      return assembleFromAll5(lastAll5, cand.filters, height, rb, out);
    }
    return filterSamplesWithMap(cand.form.samples, width, height, cand.form.bpp, cand.filters, out);
  }

  // Re-rank top candidates
  const topScr = topCands[0].scrBytes;
  const isUltraTop = topScr > 600000;
  const isExtremeTop = topScr > 450000;
  const rerankLevel = isUltraTop ? 4
    : ((topScr < 80000 || (topCands[0].form.bpp === 1 && topScr <= 190000)) ? 9 : (topScr > 240000 ? 5 : 6));
  const rerankMem = rerankLevel === 9 ? 9 : 8;
  const rerankFltLv = isUltraTop ? 4 : (topScr > 240000 ? 5 : 6);
  const rerankTol = isExtremeTop ? 1.01 : (topScr > 240000 ? 1.02 : ((rerankLevel === 9 && topScr > 80000) ? 1.015 : 1.05));
  const maxRerank = isUltraTop ? 1 : (isExtremeTop ? 2 : topCands.length);
  const ranked = [];
  for (let i = 0; i < maxRerank; i++) {
    const c = topCands[i];
    if (i > 0 && c.scrBytes > topScr * rerankTol) continue;
    const totalC = height * (width * c.form.bpp + 1);
    ensureScratchRaw(totalC);
    const cRaw = buildCandRawInto(c, _scrRawA.subarray(0, totalC));
    const zd = deflateSync(cRaw, { level: rerankLevel, memLevel: rerankMem, strategy: ZC.Z_DEFAULT_STRATEGY });
    const zf = deflateSync(cRaw, { level: rerankFltLv, memLevel: 8, strategy: ZC.Z_FILTERED });
    const locZ = zf.length < zd.length ? zf : zd;
    ranked.push({
      cand: c,
      zStream: new Uint8Array(locZ),
      totalBytes: locZ.length + c.oh,
    });
  }
  ranked.sort((a, b) => a.totalBytes - b.totalBytes);
  const bestR = ranked[0];
  const bestForm = { colourType: bestR.cand.form.colourType, bpp: bestR.cand.form.bpp, plte: bestR.cand.form.plte, trns: bestR.cand.form.trns };
  const rb1 = width * bestForm.bpp + 1;
  const bestRaw = buildCandRawInto(bestR.cand, new Uint8Array(height * rb1));
  const bestZStream = bestR.zStream;
  const bestOh = bestR.cand.oh;

  return { width, height, bestForm, bestRaw, bestZStream, bestOh };
}

function getBaseZopfliBudget(bpp, colourType, zSize) {
  if (bpp === 1) {
    if (colourType === 3) return zSize < 30000 ? { I: 7, C: 160, B: 28 } : { I: 7, C: 160, B: 32 };
    return zSize < 50000 ? { I: 7, C: 160, B: 28 } : { I: 7, C: 200, B: 32 };
  }
  if (bpp === 2) return { I: 6, C: 128, B: 28 };
  if (bpp === 3) {
    if (zSize > 550000) return { I: 3, C: 32, B: 14 };
    if (zSize > 320000) return { I: 4, C: 48, B: 18 };
    if (zSize > 200000) return { I: 5, C: 80, B: 24 };
    if (zSize > 80000) return { I: 6, C: 144, B: 30 };
    return { I: 5, C: 112, B: 28 };
  }
  if (zSize > 550000) return { I: 3, C: 32, B: 14 };
  if (zSize > 320000) return { I: 4, C: 48, B: 18 };
  if (zSize > 200000) return { I: 4, C: 64, B: 22 };
  return { I: 5, C: 128, B: 30 };
}

// Calibrated from 40 measured instances across practice/seed1-3/stress (1 unit ~= 10ms CPU)
function estimatePhase1Work(bpp, colourType, zSize) {
  if (bpp === 1) return colourType === 3 ? 85 : (zSize > 50000 ? 290 : 145);
  if (bpp === 2) return 170;
  if (bpp === 3) return zSize > 600000 ? 155 : (zSize > 260000 ? 220 : 170);
  return zSize > 600000 ? 185 : (zSize > 260000 ? 230 : 205);
}

function estimateZopfliWork(rawLen, zSize, I, C) {
  const rM = rawLen / 1000000;
  const zK = zSize / 1000;
  const b1Mul = rawLen < 1200000 ? 1.35 : 1.0;
  const compMul = zSize < rawLen * 0.035 ? 1.18 : 1.0;
  return rM * (9.0 * I + 0.15 * C + 38.0) * b1Mul * compMul + zK * 0.36;
}

// ============================================================================
// 6. Main Entrypoint (2-Phase Deterministic Work-Governor Architecture)
// ============================================================================

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const W_PASS1_CAP = 3800;

const ids = readdirSync(INPUT_DIR).sort();
const items = [];
let W_phase1 = 0;

// Phase 1: Decode + Colour/Filter Screen + Rerank for all instances (frees rgba & all5 per image)
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  const inputPath = join(INPUT_DIR, id, 'image.png');
  const { width, height, rgba } = decodePng(readFileReuse(inputPath));
  const screened = screenImage(rgba, width, height);
  const bpp = screened.bestForm.bpp;
  const ct = screened.bestForm.colourType;
  const zSize = screened.bestZStream.length;
  const base = getBaseZopfliBudget(bpp, ct, zSize);
  const w1 = estimateZopfliWork(screened.bestRaw.length, zSize, base.I, base.C);
  W_phase1 += estimatePhase1Work(bpp, ct, zSize);
  items.push({ id, ...screened, baseI: base.I, baseC: base.C, baseB: base.B, estWork: w1 });
}

// Release Phase 1 scratch buffers before Phase 2 DP allocations
_fileBuf = null;
_decRgba = null;
_decSamples = null;
_palPool = [];
_adjIdxBuf = null;
_nonPalSamples = null;
_all5Bufs = null;
_all5Cap = 0;
_scrRawA = null;
_scrRawB = null;
_scrTmp = null;
_scrCap = 0;

// Deterministic Set-Level Governor (0% wall-clock, 100% order-permutation invariant)
let totalPass1Work = 0;
for (let i = 0; i < items.length; i++) totalPass1Work += items[i].estWork;
const availPass1 = Math.max(900, W_PASS1_CAP - W_phase1);
const rho = totalPass1Work > availPass1 ? (availPass1 / totalPass1Work) : 1.0;

for (let i = 0; i < items.length; i++) {
  const it = items[i];
  const isUltra = it.bestZStream.length > 600000;
  const minI = (rho < 0.70 || (isUltra && rho < 0.78)) ? 2 : 3;
  it.p1I = rho < 1.0 ? Math.max(minI, Math.floor(it.baseI * Math.pow(rho, 0.85))) : it.baseI;
  it.p1C = rho < 1.0 ? Math.max(12, Math.floor(it.baseC * rho * (isUltra ? 0.60 : 1.0))) : it.baseC;
  it.p1B = rho < 0.85 ? Math.max(10, Math.floor(it.baseB * rho)) : it.baseB;
  it.p1Work = estimateZopfliWork(it.bestRaw.length, it.bestZStream.length, it.p1I, it.p1C);
}

// Phase 2: Pass 1 per instance + immediate write & buffer release
const NAT_I = 15, NAT_C = 1024, NAT_B = 48;
// Set-level ultra governor (deterministic: depends only on input composition).
// Native needs I>=6 to beat the JS re-rank stream, and at I>=6 a 2.7-3.7 MB
// photo raw costs ~5-14 s CPU each -- 4 such instances blew stress to
// 59.7 s CPU, so ultra-heavy sets skip native for ultra instances (JS
// zopfli at governor-minimal budgets, v2.1 parity). When ultra instances
// are rare (<=2 in the set) native at (6,256,32) is affordable and recovers
// nearly all of the full-budget gain (bench_stress: I6 within ~3 KB of I15
// on ultra raws, at ~55% of the CPU).
const NAT_ULTRA_I = 6, NAT_ULTRA_C = 256, NAT_ULTRA_B = 32;
const nUltra = items.reduce((a, x) => a + (x.bestZStream.length > 600000 ? 1 : 0), 0);
for (let i = 0; i < items.length; i++) {
  const it = items[i];
  const rowBytes = it.width * it.bestForm.bpp + 1;
  let zopStream = null;
  const isUltra = it.bestZStream.length > 600000;
  const useNative = _native !== null && (!isUltra || nUltra <= 2);
  if (useNative) {
    try {
      const baseI = isUltra ? NAT_ULTRA_I : NAT_I;
      const baseC = isUltra ? NAT_ULTRA_C : NAT_C;
      const baseB = isUltra ? NAT_ULTRA_B : NAT_B;
      const nI = rho < 1.0 ? Math.max(4, Math.floor(baseI * rho * (isUltra ? 0.75 : 1.0))) : baseI;
      const nC = rho < 1.0 ? Math.max(64, Math.floor(baseC * rho * (isUltra ? 0.5 : 1.0))) : baseC;
      const nB = rho < 0.85 ? Math.max(16, Math.floor(baseB * rho)) : baseB;
      const ns = _native.deflateZlib(it.bestRaw, it.bestForm.bpp, rowBytes, nI, nC, nB);
      if (ns && ns.length >= 6 && (ns[0] & 0x0f) === 8) zopStream = ns;
    } catch { zopStream = null; }
  }
  if (zopStream === null) {
    const useH6 = it.bestForm.bpp >= 3 && it.bestZStream.length <= 450000;
    const seedSplits = extractDualSeedSplits(it.bestRaw, it.height, rowBytes, it.bestForm.bpp);
    zopStream = zopfliDeflateZlib(it.bestRaw, it.bestForm.bpp, rowBytes, it.p1I, it.p1C, it.p1B, seedSplits, useH6);
  }
  const winForm = it.bestForm;
  const winStream = zopStream.length < it.bestZStream.length ? zopStream : it.bestZStream;

  const outPng = encodePng(it.width, it.height, winForm.colourType, winForm.plte, winForm.trns, winStream);
  const outDir = join(OUTPUT_DIR, it.id);
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, 'image.png'), outPng);
  it.bestRaw = null;
}
