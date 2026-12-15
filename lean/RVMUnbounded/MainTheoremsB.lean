/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-/
module

public import RVMUnbounded.Core
public import RVMUnbounded.DynamicShellOsgood
public import RVMUnbounded.UniquenessNonvacuity

/-!
# Section 1 & Section 7: Quantitative `R`-Uniform Cumulative Gradient Budget Bounds, Cone Uniqueness, and Sharpness Contrast

Quantitative reductions for Theorems 1.1, 1.3, 6.3, 7.3, and Proposition A.1 (Appendix A.2) of
*3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*:
1. From `GradientBudgetAndConeData` (an `R`-indexed cumulative gradient budget `M^{(R)}(t)` obeying Eq. (6.20) with
   a common `R`-independent constant `C(T)`), derives `R`-uniform finite-horizon bounds on `M^{(R)}(t)`:
   `M^{(R)}(t) ≤ 2 exp(C(T) t)` (`k > 4`), `M^{(R)}(t) ≤ 4^{exp(C(T) t)}` (`k = 4`), and
   `∃ B, ∀ R ≥ 1, ∀ t ∈ [0, T], M^{(R)}(t) ≤ B` for every `k ≥ 4`;
2. Derives finite-horizon (`0 ≤ T < L`) shrinking-cone weighted `L²` stability
   `H_L(t) ≤ exp(Λ(T) t) H_L(0)` and uniqueness (`H_L(0) = 0 → H_L(t) = 0`);
3. Pairs these with the unconditional sharp `k = 3` analytic contrast: non-integrability of
   `r² (1 + r)^{-k}` on `[1, ∞)` for `k ≤ 3`, radial kinetic-energy integrability at `k = 4`
   (Eq. (A.1)), and angular-beam kinetic-energy shell summability across `3 < k < 4` (Eq. (A.2)).
-/

namespace RVMUnbounded

@[expose] public section

noncomputable section

/-- **Quantitative Reductions for Theorems 1.1, 1.3, 6.3, 7.3, and Proposition A.1 (`MainTheoremsB`).** -/
theorem target10_thm11_and_thm13_global_classical_and_sharpness :
    ∀ (ctx : RVMExternalContext) (datum : AdmissibleDatum ctx)
      (_hk4 : 4 ≤ datum.k)
      (data : GradientBudgetAndConeData ctx datum),
      (∀ (T : ℝ), 0 ≤ T →
        (4 < datum.k → ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
          data.gradBudget R t ≤ 2 * Real.exp (data.shellConst T * t)) ∧
        (datum.k = 4 → ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
          data.gradBudget R t ≤ (4 : ℝ) ^ (Real.exp (data.shellConst T * t))) ∧
        (∃ B : ℝ, ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T, data.gradBudget R t ≤ B)) ∧
      (∀ (L T : ℝ), 0 ≤ T → T < L →
        (∀ t ∈ Set.Icc 0 T,
          data.coneDiffEnergy L t ≤ Real.exp (data.coneRate T * t) * data.coneDiffEnergy L 0) ∧
        (data.coneDiffEnergy L 0 = 0 → ∀ t ∈ Set.Icc 0 T, data.coneDiffEnergy L t = 0)) ∧
      (∀ (k : ℝ), k ≤ 3 →
        ¬ MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * (1 + r) ^ (-k)) (Set.Ici 1)) ∧
      MeasureTheory.IntegrableOn
        (fun r : ℝ => r ^ 2 / ((1 + r ^ 2) ^ ((3 : ℝ) / 2) * (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3))
        (Set.Ioi 0) ∧
      (∀ (k : ℝ), 3 < k → k < 4 →
        Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ (4 - k - 2 * ((5 - k) / 4)))) := by
  intro ctx datum hk4 data
  refine ⟨?_, ?_, k_le_3_nonintegrable, k4_radial_kinetic_integrable, ?_⟩
  · intro T hT
    have hgt : 4 < datum.k → ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
        data.gradBudget R t ≤ 2 * Real.exp (data.shellConst T * t) := by
      intro hkgt R hR
      exact linear_gronwall_from_two T (data.shellConst T) hT (data.hShellConstNonneg T hT)
        (data.gradBudget R) (data.hGradInit R hR) (data.hGradDiff R hR T hT)
        (data.hShellLinear hkgt T hT R hR)
    have heq : datum.k = 4 → ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
        data.gradBudget R t ≤ (4 : ℝ) ^ (Real.exp (data.shellConst T * t)) := by
      intro hkeq R hR
      exact osgood_gronwall_k_eq_4 T (data.shellConst T) hT (data.hShellConstNonneg T hT)
        (data.gradBudget R) (data.hGradInit R hR) (fun t ht => data.hGradGeTwo R hR t ht.1)
        (data.hGradDiff R hR T hT) (data.hShellOsgood hkeq T hT R hR)
    refine ⟨hgt, heq, ?_⟩
    rcases lt_or_eq_of_le hk4 with hkgt | hkeq
    · refine ⟨2 * Real.exp (data.shellConst T * T), fun R hR t ht => ?_⟩
      have hle := hgt hkgt R hR t ht
      have hmul : data.shellConst T * t ≤ data.shellConst T * T :=
        mul_le_mul_of_nonneg_left ht.2 (data.hShellConstNonneg T hT)
      exact le_trans hle (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmul) (by norm_num))
    · refine ⟨(4 : ℝ) ^ (Real.exp (data.shellConst T * T)), fun R hR t ht => ?_⟩
      have hle := heq hkeq.symm R hR t ht
      have hmul : data.shellConst T * t ≤ data.shellConst T * T :=
        mul_le_mul_of_nonneg_left ht.2 (data.hShellConstNonneg T hT)
      exact le_trans hle (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.exp_le_exp.2 hmul))
  · intro L T hT hTL
    exact shrinking_cone_gronwall_uniqueness T (data.coneRate T) hT (data.hConeRateNonneg T hT)
      (data.coneDiffEnergy L) (data.hConeDiffNonneg L T hT hTL)
      (data.hConeDiffDiff L T hT hTL) (data.hConeDiffODE L T hT hTL)
  · intro k hk3 hk4'
    exact (strip_nonvacuity_shells k hk3 hk4').2.2.2.1

end

end

end RVMUnbounded
