# Localized 3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/FMDTD.NLZYF  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25662686  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25250259  
**Hexagon Math:** https://hexagonmath.org/2612.02451

## Abstract

Whether three-dimensional relativistic plasmas stay smooth without momentum cutoffs has long stood open in kinetic theory. Earlier proofs of global smoothness for large particle densities without symmetry assumed initial momentum support bounded over each bounded region of space. For each k <= 3, Shunia (2026) constructed smooth finite-energy data, bounded by a multiple of (1 + |v|^2)^(-k/2) in momentum v, that admit no classical continuation past time t = 1. We study Gauss-compatible finite-energy multispecies Vlasov-Maxwell data with such a tail bound for k > 3, without momentum cutoff, smallness, symmetry, neutrality, or pointwise spatial decay. Smooth external fields and smooth integrable static background charges are allowed, all bounded together with their derivatives. For every k >= 4 and smooth initial data, with bounded field derivatives and with tail exponents above 3 for every derivative of the particle densities, we prove global smooth solutions with exact energy balance (energy is conserved absent an external electric field). With such initial fields, this includes Maxwell-Jüttner thermal plasmas of constant temperature and product power-law plasmas with k > 4, both with smooth integrable spatial profiles that have bounded derivatives. The solutions are unique among classical solutions with bounded fields and first field derivatives and with such tail bounds on the particle densities and their first derivatives, on finite time intervals. For every k > 3 and C^1 initial data, with bounded field gradients and with spatial gradients of the particle densities integrable in v uniformly in space, we bound the momentum change, the fields, the charge densities, and the local L^2 norms of the field gradients on finite time intervals, uniformly along explicit smooth approximations, and obtain global renormalized solutions as subsequential limits.

## Lean 4 Verification

**Partial formalization only.** Lean 4 source: https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/main/lean (checked with lake comparator using nanoda 0.4.32). 8 of 10 checked statements are proved unconditionally (scalar and geometric estimates, among them the ball-exit step of Theorem 5.1 and the scalar comparison steps behind the damping bounds of Lemma 6.2 and the growth bounds of Theorem 6.3, stated from differential inequalities that this paper proves by hand), and 2 (the cutoff-independent bounds on the momentum change and on the field-gradient budget, used for Theorems 1.1, 1.2, 1.3, and 1.4) are proved from estimates that this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3, and Theorem 1.4 are not formalized as stated.

Theorem numbers as in version 5 of the paper. What is proved and what is missing stands in [lean/README.md](lean/README.md).

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_relativistic-vlasov-maxwell-unbounded/

## Contents

- `paper/rvm_unbounded_global_v5.pdf`: the paper (v5, 36 pages).
- `paper/rvm_unbounded_global_v5.tex`: its LaTeX source.
- `paper/figs/fig1_timeline_145.pdf, paper/figs/fig2_shells_damping_145.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v2/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 01:55:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:20:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:56:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 17:30:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981712** (`2026-12-26 17:54:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
