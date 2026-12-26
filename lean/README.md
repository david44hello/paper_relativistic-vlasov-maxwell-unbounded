<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization only.** Theorems 1.1, 1.2, 1.3 and 1.4 of the paper are not formalized as stated. Lean checks ten supporting statements. Eight are proved outright. Two take steps of this paper's own proof as hypotheses (listed below). The paper proves those steps by hand, and they are not formalized in Lean. No custom axioms are declared.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs of the ten statements. | passed |
| nanoda | An independent proof checker agrees with Lean. | passed |
| Comparator | The proofs match the ten selected Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_relativistic-vlasov-maxwell-unbounded/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization (partial): Localized 3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs

Theorem numbers as in version 5 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded).

## What is proved in Lean

**Eight statements, proved outright.** They are scalar and geometric estimates that the paper uses:

1. Relativistic kinematics, the light-cone identity for the energy flux, and the scalar energy comparison (Section 1.1, Lemmas 2.3 and 2.6).
2. The background-charge shift, the kinematic identities behind the signed cancellation and the weights of the mollified data (Lemmas 2.1 and 2.2, Proposition 2.4).
3. The exponents and dyadic sums of the tail estimate for k > 2, and the empty small sector of the polar cap (Lemmas 3.1 and 4.1, Proposition 4.4).
4. The ball-exit step and the constants of the bootstrap (Theorem 5.1).
5. The scalar comparison steps behind the damping bounds (Lemma 6.2).
6. The dyadic sums and scalar growth bounds in Theorem 6.3 (linear comparison for k > 4, Osgood comparison for k = 4), and the scalar integral comparison in Theorem 6.4.
7. The algebra of the Fourier modes and the dyadic sum for k > 3 (Theorem 7.1).
8. The exponents and the scalar comparison of the uniqueness proof, and scalar integrability tests for the example data (Theorem 7.3, Proposition A.1).

Where a step is a comparison argument, Lean starts from the differential inequality. The paper derives that inequality by hand.

**Two deductions from estimates proved by hand.** Both use the parameter records `RVMExternalContext` and `AdmissibleDatum` in [Core.lean](RVMUnbounded/Core.lean). They specify the mass and charge bounds, the external electric field bound and its zero-field case, the decay exponent k > 3, and the initial constants. Each deduction takes one further record of estimates.

- **Momentum change and energy** (`target5`, Theorems 1.2, 1.4 and 5.1, Proposition 7.2). `DisplacementAndEnergyData` supplies the conversion to physical momentum, a sequence of threshold crossing times with lower bounds on the gaps, and a differentiable energy with its initial value and derivative bound. Lean derives a ceiling independent of the cutoff, weight estimates and a scalar energy bound, including conservation when the external electric field vanishes.
- **Gradient budget and shrinking cones** (`target10`, Theorems 1.1, 1.3, 6.3 and 7.3). Here k ≥ 4. `GradientBudgetAndConeData` supplies a differentiable scalar budget starting at 2 and bounded below by 2, its linear or Osgood differential inequality with a common coefficient, and a nonnegative differentiable difference energy on shrinking cones with a growth inequality. Lean bounds the budget uniformly in the cutoff and propagates the difference estimate. It also proves scalar integrability and summability tests.

The paper derives these estimates for solutions of the equations. Lean does not prove that those solutions supply the two records.

## What is not in Lean

- Theorems 1.1, 1.2, 1.3 and 1.4 as stated.
- The existence theory for the equations with a cutoff, and the passage to the limit when the cutoff is removed.
- The field estimates from the integral formulas, the compactness arguments, and the renormalized solutions.
- The construction of the smooth example data.
- The results of other authors that the paper cites.

[CLAIM_MAP.tsv](../notes/CLAIM_MAP.tsv) lists each of the ten statements with its place in the paper and its limits. [WHAT_TO_READ.md](../notes/WHAT_TO_READ.md) says where to start.

The one file with open proofs is `../comparator/Challenge.lean`. It states the ten theorems for the independent check with `lake comparator`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE-APACHE`.
