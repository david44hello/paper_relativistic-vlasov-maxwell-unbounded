# What to Read First (`RVMUnbounded`)

Guide for readers auditing the Lean 4 (`v4.35.0`) formalization of *3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.

## 1. Frozen Statement Specifications (6-File Manifest)
Verify integrity first with `sha256sum -c notes/FROZEN_STATEMENTS_SHA256SUMS`:
1. `lean/RVMUnbounded/Core.lean` — 3D Euclidean & relativistic definitions plus the two quantitative input records (`DisplacementAndEnergyData`, `GradientBudgetAndConeData`), with no assumed conclusion propositions.
2. `comparator/Challenge.lean` — Exact `theorem ... := by sorry` signatures of all 10 headline targets checked by Lake Comparator (`comparator/comparator.json`).
3. `notes/CLAIM_MAP.tsv` — Exact mapping from each of the 10 Lean targets to its paper section/theorem anchor, scope class (`unconditional` vs. `quantitative_reduction`), and explicit scope limits.

## 2. Mechanical Sample-Inhabitance Witnesses (Outside `Challenge.lean`)
- `lean/RVMUnbounded/ConsistencyWitnesses.lean` — Proves joint sample inhabitance of `JointRVMQuantitativeData` in two explicitly typed regimes (`k = 4, E_ext ≡ 0` and `4 < k, ¬ E_ext ≡ 0`). These demonstrate logical non-vacuity of the parameter/ODE records and are not PDE existence proofs.

## 3. Standalone Unconditional Estimates (8 of 10 Targets)
- `RVMUnbounded/KinematicsEnergy.lean` (`target1`): 3D relativistic kinematics, mass scaling, Poynting light-cone algebra, scalar energy Grönwall & conservation, initial-cone kernel algebra, exact 1D polar `intervalIntegral`.
- `RVMUnbounded/SignedAndMollifier.lean` (`target2`): Two exact unit-mass 3D kinematic identities for Prop. 2.4, `q_α` 1-Lipschitzness, mollifier weight propagation & `R → ∞` limits, background-charge shift identity, scalar triangle splitting skeleton.
- `RVMUnbounded/TailAndPolarCap.lean` (`target3`): Tail floor `p/256`, all 8 `k > 2` Lemma 3.1 exponents, exact dyadic geometric tail sum, pointwise near/far `h`-balancing inequality, Polar-Cap Lumping empty small sector, scalar absorptions for Prop. 4.4 (`k > 3`) and Appendix A.1.
- `RVMUnbounded/BootstrapBallExit.lean` (`target4`): Strict-improvement constants (`η = 1/256`, `M`, `A`), small-`w` dichotomy, **Geometric Ball-Exit Lemma in `ℝ³`**, Eq. (5.2) doubling-time step bound, finite harmonic telescoping ceiling.
- `RVMUnbounded/JacobianDamping.lean` (`target6`): `velDerivApply` action bound, high-momentum floor under `|V - v| ≤ 2 D`, and Lemma 6.2(1)–(3) weighted Grönwall ODE bounds for differentiable nonnegative scalar majorants.
- `RVMUnbounded/DynamicShellOsgood.lean` (`target7`): Dynamic dyadic shell sums, linear Grönwall (`k > 4`), **Osgood–Grönwall (`k = 4`, `M(t) ≤ 4^{exp(C t)}`)**, and Theorem 6.4 scalar linear integral-Grönwall closure.
- `RVMUnbounded/FourierDuhamelH1.lean` (`target8`): Real-component transverse Maxwell mode identity, pointwise algebraic multiplier bound `|a_{σ,α}| ≤ √2/√d_σ`, scalar shell product, and unconditional `k > 3` dyadic shell summability.
- `RVMUnbounded/UniquenessNonvacuity.lean` (`target9`): Shrinking-cone weighted `L²` exponents, boundary flux non-positivity, scalar Grönwall uniqueness, Eq. (A.1) (`k = 4`) radial kinetic-energy integrability & log absorption, Eq. (A.2) (`3 < k < 4`) `β₀` shell summability & disjointness, and `k ≤ 3` non-integrability contrast.

## 4. `R`-Uniform Quantitative Reductions (2 of 10 Targets)
- `RVMUnbounded/MainTheoremsA.lean` (`target5`): Derives `R`-independent physical displacement ceiling `D(T)` from per-horizon doubling-time gaps, propagates pointwise polynomial/exponential tails under `|v - v_in| ≤ D(T)`, proves `k > 3` shell summability, and proves scalar energy Grönwall & `E_ext = 0` conservation.
- `RVMUnbounded/MainTheoremsB.lean` (`target10`): Derives `R`-uniform finite-horizon bounds on the cumulative gradient budget `M^{(R)}(t)` (`k > 4` linear, `k = 4` Osgood), finite-horizon (`T < L`) shrinking-cone scalar stability/uniqueness, and the `k ≤ 3` vs. `k = 4` / `3 < k < 4` integrability/summability contrast.

## 5. Axiom Audit
- `lean/PrintAxioms.lean`: Runs `#print axioms` on all 10 headline targets and both joint sample-inhabitance witnesses; only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) appear.
