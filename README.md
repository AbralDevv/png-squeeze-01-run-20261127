# Squeeze screenshots into the smallest PNG — png-squeeze-01-run-20261127

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/competitions/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/AbralDevv/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/competitions/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/AbralDevv/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/competitions/png-squeeze-01-run-20261127)

A lossless PNG re-encoder entered in
[Squeeze screenshots into the smallest PNG, 27 November 2026](https://make.fun/competitions/png-squeeze-01-run-20261127)
on make.fun. `main.ts` reads each screenshot from `/input/<id>/image.png`
and writes the same image, pixel-for-pixel (including the colour of fully
transparent pixels), as the smallest PNG it can, to
`/output/<id>/image.png`.

How it squeezes:

- A self-contained PNG codec (CRC-32, Adler-32, inflate/deflate, decoding
  every colour type) — no dependencies, Node 22 built-ins only.
- Colour-type and palette reduction: flat screenshots collapse to a palette
  (or grey / grey+alpha), rich and alpha captures keep RGB/RGBA only where
  the palette would not pay. Flat palette images also screen multi-scanline
  superstring palettes (Color-Invariant K=4 De Bruijn Sub+Up and K=2 Paired
  Scanline Up) plus selective identical-row Up overrides; greyscale images
  with anti-aliased UI/text over gradients automatically build monotonic
  shadow-ramps assigned via Smooth-CC connected components.
- Adaptive filtering: per-row filter trials plus boundary refinement, so
  flat areas, text edges, gradients and photo-like patches each get the
  filter that compresses best.
- Optimal-parsing deflate in the manner of zopfli, with a deterministic
  iteration budget (budgeted by work, never by the wall clock, so two runs
  write byte-identical output), and the smallest stream wins between the
  zopfli-style encoder and zlib at levels 9, 6 and 5. The optimal parse
  runs in a bundled native N-API addon (`zopfli.c` → `zopfli.node`,
  stripped, 96.5 KB, needs only glibc ≥ 2.14); if the addon cannot load,
  the pure-JS zopfli in `main.ts` runs instead.
- Set-level deterministic governor: ultra-photo instances (re-rank stream
  over 600 KB) skip the native pass when the set is ultra-heavy, or run
  it at a reduced budget when they are rare, so every set stays inside
  the CPU budget.

Practice set (kit, 8 instances, 1280×720): **818,708 / 1,000,000**,
against the house baseline fixed-paeth 1.0.0 at **420,399** (+94.7%).
Per instance: i001 907,288 · i002 833,985 · i003 791,124 · i004 786,895 ·
i005 864,769 · i006 786,176 · i007 785,042 · i008 794,385 — all 8 answered,
deterministic across two runs (grade-local, byte-identical
result_sha256).

Run: `node main.ts` (reads `/input/<id>/image.png`, writes
`/output/<id>/image.png`; `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`
override the directories). One run over the whole 8-instance set, well
inside the 60-second wall budget.
