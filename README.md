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
  the palette would not pay.
- Adaptive filtering: per-row filter trials plus boundary refinement, so
  flat areas, text edges, gradients and photo-like patches each get the
  filter that compresses best.
- Optimal-parsing deflate in the manner of zopfli, with a deterministic
  iteration budget (budgeted by work, never by the wall clock, so two runs
  write byte-identical output), and the smallest stream wins between the
  zopfli-style encoder and zlib at levels 9, 6 and 5.

Practice set (kit, 8 instances, 1280×720): **800,367 / 1,000,000**,
against the house baseline fixed-paeth 1.0.0 at **420,399** (+90.4%).
Per instance: i001 823,778 · i002 831,636 · i003 791,007 · i004 764,854 ·
i005 827,917 · i006 786,050 · i007 782,439 · i008 795,255 — all 8 answered,
deterministic across two runs.

Run: `node main.ts` (reads `/input/<id>/image.png`, writes
`/output/<id>/image.png`; `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`
override the directories). One run over the whole 8-instance set, well
inside the 60-second wall budget.
