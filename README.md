# 3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/FMDTD.NLZYF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25582467  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25250259  
**Hexagon Math:** https://hexagonmath.org/2612.02451

## Abstract

Whether three-dimensional relativistic plasmas stay smooth without momentum cutoffs has long stood open in kinetic theory. Prior general nonsymmetric large-data results required compact momentum support, while Shunia (2026) showed that tails in momentum v decaying as (1 + |v|^2)^(-k/2) with k <= 3 can fail to continue past time t = 1. We remove the momentum cutoff across the integrable-tail range for finite-energy multispecies Vlasov-Maxwell plasmas, with no smallness, symmetry, neutrality, or pointwise spatial decay, allowing static background charges and bounded external fields with bounded derivatives. For every k > 3, we prove a uniform momentum-change bound, bounded fields and charge densities, locally square-integrable field gradients, and global renormalized solutions. For every k >= 4, covering localized Maxwell-Jüttner thermal plasmas and power-law plasmas with k > 4, we prove global smooth solutions, uniqueness, and exact energy balance (conserved absent an external electric field).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v1.11/lean (checked with lake comparator using nanoda 0.4.32). 8 of 10 checked statements are proved unconditionally (scalar and geometric estimates, among them the ball-exit step of Theorem 5.1 and the scalar comparison steps behind the damping bounds of Lemma 6.2 and the growth bounds of Theorem 6.3, stated from differential inequalities that this paper proves by hand), and 2 (the cutoff-independent bounds on the momentum change and on the field-gradient budget, used for Theorems 1.1, 1.2, 1.3, and 1.4) are proved from estimates that this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3, and Theorem 1.4 are not formalized as stated.

## Contents

- `paper/rvm_unbounded_global_v3.pdf`: the paper (v3, 35 pages).
- `paper/rvm_unbounded_global_v3.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
