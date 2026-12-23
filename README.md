# 3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/FMDTD.NLZYF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25548861  

## Abstract

Whether three-dimensional relativistic plasmas stay smooth without momentum cutoffs has long stood open in kinetic theory. Prior general nonsymmetric large-data results required compact momentum support, while Shunia (2026) showed that tails in momentum `v` decaying as `(1 + |v|²)^{-k/2}` with `k ≤ 3` can fail to continue past time `t = 1`. We remove the momentum cutoff across the integrable-tail range for finite-energy multispecies Vlasov–Maxwell plasmas, with no smallness, symmetry, neutrality, or pointwise spatial decay, allowing bounded external fields and static background charges. For every `k > 3`, we prove a uniform momentum-change bound, bounded fields and charge densities, locally square-integrable field gradients, and global renormalized solutions. For every `k ≥ 4`, covering localized Maxwell–Jüttner thermal plasmas and power-law plasmas with `k > 4`, we prove global smooth solutions, uniqueness, and exact energy balance (conserved absent an external electric field).

## Preprint & Verification Files

- `paper/rvm_unbounded_global_v2.pdf` — Preprint manuscript (`v2`, 34 pages).
- `paper/rvm_unbounded_global_v2.tex` — Complete standalone LaTeX source (uses figures in `paper/figs/`).
- `paper/figs/fig1_timeline_145.pdf`, `paper/figs/fig2_shells_damping_145.pdf` — Figures 1 and 2 included by the LaTeX source.
- `lean/`, `comparator/`, `notes/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization, Lake Comparator challenge (`10` statement-locked headline targets + `2` joint consistency witnesses), claim map, and frozen statement hashes.
- `CITATION.cff` — Citation metadata (CFF 1.2.0).
- `SHA256SUMS` — SHA-256 checksums for the preprint, figures, and root metadata files.

### Paper Section Layout

- **Sec. 1** Introduction; **Sec. 2** Setup, Mollification, and Mass Normalization; **Sec. 3** Tail Suppression for High-Momentum Bins; **Sec. 4** Bulk Closure Across All Receiver Scales; **Sec. 5** Bootstrap Closure and Ball-Exit Doubling; **Sec. 6** Uniform `C⁰`, `C¹`, and `C^∞` Regularity; **Sec. 7** Local `H¹` Regularity, Limits, and Uniqueness; **Sec. 8** Discussion.
- **App. A** External Magnetic Balance and Explicit Non-Vacuous Data Families; **App. B** Deferred Setup Proofs and Constant Tracking for Section 2; **App. C** Deferred Dyadic Verifications for Sections 3 and 4; **App. D** Deferred Proofs for Sections 6 and 7.

---

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v1.11/lean (checked with `lake comparator` using `nanoda` 0.4.32). 8 of 10 checked statements are proved unconditionally (scalar and geometric estimates, among them the ball-exit step of Theorem 5.1 and the scalar comparison steps behind the damping bounds of Lemma 6.2 and the growth bounds of Theorem 6.3, stated from differential inequalities that this paper proves by hand), and 2 (the cutoff-independent bounds on the momentum change and on the field-gradient budget, used for Theorems 1.1, 1.2, 1.3, and 1.4) are proved from estimates that this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3, and Theorem 1.4 are not formalized as stated.

Target by target:

- **8 of 10 targets (`target1`–`target4`, `target6`–`target9`) are 100% unconditional Lean 4 + Mathlib theorems** with **zero** external interfaces:
  - exact 3D relativistic kinematics, light-cone deficit bounds, mass-normalization invariance, 3D Poynting light-cone algebra, scalar energy Grönwall ODE & exact zero-derivative conservation, initial-cone kernel algebra, and the exact 1D polar integral `∫_{-1}^1 (1 - r s)^{-1/2} ds = 4 / (√(1+r) + √(1-r)) ≤ 4`;
  - two exact unit-mass 3D kinematic identities underlying Eq. (2.18), 1-Lipschitzness of `q_α`, mollifier weight propagation `(1 + ε)^k ≤ 2^k` and sharp `R → ∞` limits, exact background-charge shift identity, and the scalar triangle-inequality splitting skeleton for Eq. (2.2);
  - tail floor `p / 256`, all eight Lemma 3.1 dyadic exponents `≥ (k - 2)/2 > 0` (`k > 2`), exact dyadic geometric tail sum `P^{-δ}/(2^δ - 1)`, pointwise near/far `h`-balancing inequality, Polar-Cap Lumping empty small sector, and scalar absorptions `I P^{3 - k} ≤ P √I` (`k > 3`) and `I P^{2/3} ≤ P √I` (Appendix A.1);
  - exact bootstrap strict-improvement constants (`η = 1/256`, `M`, `A`), small-`w` dichotomy, the **Geometric Ball-Exit Lemma** for arbitrary continuous curves in `ℝ³`, explicit Eq. (5.2) doubling-time step lower bounds, and finite harmonic telescoping divergence `N ≤ (n₀ + 2) exp(T₀ / c₀) - 2`;
  - `velDerivApply` formula action bound, high-momentum floor preservation under subarc displacement `|V - v| ≤ 2 D`, and Lemma 6.2(1)–(3) weighted Grönwall ODE bounds for differentiable nonnegative scalar majorants `Z_X, Z_V`;
  - dynamic dyadic shell sums, linear Grönwall (`k > 4`), **Osgood–Grönwall (`k = 4`, `M(t) ≤ 4^{exp(C t)}`)**, and Theorem 6.4 scalar linear integral-Grönwall closure;
  - real-component transverse Maxwell mode identity `|Z_+|² + |Z_-|² = 2 (|Π E|² + |Π B|²)`, pointwise algebraic Fourier–Duhamel multiplier bound `|a_{σ,α}| ≤ √2 / √d_σ`, scalar shell product, and unconditional `k > 3` dyadic shell summability of `P^{3 - k} √log(2 + P)`;
  - shrinking-cone weighted `L²` exponents (`σ = min(k, k₂)/2 > 3/2`), boundary flux non-positivity on `∂B_{L - t}`, scalar Grönwall uniqueness/stability, radial kinetic-energy integrability and all-order log absorption for Eq. (A.1) (`k = 4`), `β₀ = (5 - k)/4` shell summability and disjointness for Eq. (A.2) (`3 < k < 4`), and the sharp `k ≤ 3` non-integrability contrast on `[1, ∞)`.
- **2 of 10 targets (`target5`, `target10`) prove the paper's substantive `R`-uniform quantitative reductions** over quantitative scalar/sequence records (`DisplacementAndEnergyData`, `GradientBudgetAndConeData` in `lean/RVMUnbounded/Core.lean`):
  - `target5` derives a single `R`-independent physical displacement ceiling `D(T)` from per-horizon `R`-independent doubling-time gap sequences (no pre-supplied ceiling), propagates pointwise polynomial and exponential envelopes along `|v - v_in| ≤ D(T)` with sharp `R → ∞` limits, proves unconditional `k > 3` Fourier–Duhamel shell summability, and derives scalar energy Grönwall plus exact `E_ext = 0` conservation.
  - `target10` derives `R`-uniform finite-horizon bounds on the cumulative gradient budget `M^{(R)}(t)` from the two cases of Eq. (6.20) (linear Grönwall for `k > 4`, Osgood–Grönwall for `k = 4`), derives finite-horizon (`0 ≤ T < L`) shrinking-cone scalar stability/uniqueness, and establishes the unconditional `k ≤ 3` non-integrability vs. `k = 4` / `3 < k < 4` convergence contrast.
- **Explicit PDE Boundary:** Fixed-`R` PDE existence, 3D Newtonian convolution integrals, Glassey–Strauss retarded integral representations, Fourier transforms, Aubin–Lions / Arzelà–Ascoli compactness, DiPerna–Lions commutator renormalization, and cited literature `k ≤ 3` non-continuation constructions remain in the paper and are outside this Lean formalization.
- **Mechanical Sample-Inhabitance Witnesses (`lean/RVMUnbounded/ConsistencyWitnesses.lean`):** Separately proves joint sample inhabitance of `JointRVMQuantitativeData` in two explicitly typed regimes (`k = 4, E_ext ≡ 0` and `k > 4, ¬ E_ext ≡ 0`) to confirm logical consistency of the quantitative input records (not PDE existence).

### Target Map

| Target | Paper Anchor | Scope Class | Module |
| :--- | :--- | :--- | :--- |
| `target1_kinematics_poynting_and_energy` | Sec. 1.1, Eq. (2.3), Lemma 2.3, Mass Norm. (2.15), Lemma 2.6 | Unconditional | `RVMUnbounded/KinematicsEnergy.lean` |
| `target2_signed_cancellation_and_mollifier_weights` | Lemmas 2.1, 2.2, Prop. 2.4 | Unconditional | `RVMUnbounded/SignedAndMollifier.lean` |
| `target3_tail_suppression_and_polar_cap` | Sec. 3, Lemma 3.1, Lemma 4.1(1), Prop. 4.4, Appendix A.1 | Unconditional | `RVMUnbounded/TailAndPolarCap.lean` |
| `target4_ball_exit_and_bootstrap_closure` | Theorem 5.1 Steps 1–2, Eq. (5.2) | Unconditional | `RVMUnbounded/BootstrapBallExit.lean` |
| `target5_thm12_and_thm14_global_k_gt_3_and_external_fields` | Quantitative reductions for Thms. 5.1, 1.2, 1.4, Prop. 7.2 | Quantitative reduction | `RVMUnbounded/MainTheoremsA.lean` |
| `target6_lem62_characteristic_jacobian_damping` | Lemma 6.2 Eqs. (6.8)–(6.12) | Unconditional | `RVMUnbounded/JacobianDamping.lean` |
| `target7_thm63_dynamic_shell_gronwall_and_osgood` | Theorem 6.3 Eq. (6.20), Theorem 6.4 | Unconditional | `RVMUnbounded/DynamicShellOsgood.lean` |
| `target8_thm71_fourier_duhamel_h1_shells` | Theorem 7.1 Step 2 Eqs. (7.6)–(7.7) | Unconditional | `RVMUnbounded/FourierDuhamelH1.lean` |
| `target9_thm73_and_propA1_uniqueness_and_nonvacuity` | Theorem 7.3, Prop. A.1 (Appendix A.2) Eqs. (A.1)–(A.2) | Unconditional | `RVMUnbounded/UniquenessNonvacuity.lean` |
| `target10_thm11_and_thm13_global_classical_and_sharpness` | Quantitative reductions for Thms. 1.1, 1.3, 6.3, 7.3, Prop. A.1 | Quantitative reduction | `RVMUnbounded/MainTheoremsB.lean` |

### Reproducing Verification Locally

From the repository root:

```bash
# 1. Verify preprint/root checksums and frozen statement hashes, build the Lean 4.35.0
#    library (0 warnings, 0 sorry), audit axioms, and replay with leanchecker
sha256sum -c SHA256SUMS &&
sha256sum -c notes/FROZEN_STATEMENTS_SHA256SUMS && (
  cd lean &&
  lake build RVMUnbounded &&
  lake env lean PrintAxioms.lean &&
  lake env leanchecker --verbose RVMUnbounded
)
```

To verify all 10 headline targets against the frozen challenge with Lake Comparator, assemble a clean scratch directory combining `lean/RVMUnbounded`, `lean/RVMUnbounded.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml`, and run:

```bash
lake --no-cache comparator --config=comparator.json
```

## License

- **Preprint manuscript (`paper/`):** All rights reserved. Copyright (c) 2026 Dave Goel (see [LICENSE](LICENSE)).
- **Lean 4 formalization, Lake Comparator files, and notes (`lean/`, `comparator/`, `notes/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [LICENSE-APACHE](LICENSE-APACHE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 01:55:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
