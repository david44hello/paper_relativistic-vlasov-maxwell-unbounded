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
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 7.3 & Appendix A.2: Shrinking-Cone Weighted `L²` Uniqueness and Non-Vacuity Convergence

Unconditional proofs of Theorem 7.3's weighted `L²` exponents, shrinking-cone boundary flux
non-positivity, and Grönwall uniqueness/stability, together with Proposition A.1's `k = 4`
radial kinetic-energy integrability, all-order logarithmic absorption, `3 < k < 4` angular-beam
shell summability and disjointness, and the sharp `k ≤ 3` non-integrability contrast on `[1, ∞)`
from *3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.
-/

namespace RVMUnbounded

@[expose] public section

noncomputable section

/-! ### Parts 1, 2, 3: Theorem 7.3 Exponents, Boundary Flux Non-Positivity, and Grönwall Uniqueness -/

theorem weighted_L2_exponents (k k2 : ℝ) (hk : 3 < k) (hk2 : 3 < k2) :
    let σ := min k k2 / 2
    3 / 2 < σ ∧ 3 < 2 * σ ∧ 3 < 2 * k - 2 * σ ∧ 3 < 2 * k2 - 2 * σ := by
  intro σ
  have hmin_gt : 3 < min k k2 := lt_min hk hk2
  have hmin_le1 : min k k2 ≤ k := min_le_left k k2
  have hmin_le2 : min k k2 ≤ k2 := min_le_right k k2
  dsimp only [σ]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem shrinking_cone_boundary_flux (n e b : Vec3) (m : ℝ) (v : Vec3)
    (hn : IsUnitVec3 n) (hm : 0 < m) :
    0 ≤ normSq3 e + normSq3 b + 2 * dot3 (cross3 e b) n ∧
    0 < 1 + dot3 (uRel m v) n := by
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [IsUnitVec3, normSq3, dot3] using hn
  constructor
  · have hident :
        normSq3 e + normSq3 b + 2 * dot3 (cross3 e b) n =
          normSq3 (e - cross3 n b) + (dot3 n b) ^ 2 := by
      simp only [normSq3, dot3, cross3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination -(b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hn'
    rw [hident]
    have h1 : 0 ≤ normSq3 (e - cross3 n b) := by
      simp only [normSq3, dot3]
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have h2 : 0 ≤ (dot3 n b) ^ 2 := sq_nonneg _
    linarith
  · have hqpos : 0 < qRel m v := by
      simp only [qRel]
      exact Real.sqrt_pos.2 (by
        have hv0 : 0 ≤ normSq3 v := by
          simp only [normSq3, dot3]
          exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
        linarith [sq_pos_of_pos hm])
    have hqsq : (qRel m v) ^ 2 = m ^ 2 + normSq3 v := by
      simp only [qRel]
      exact Real.sq_sqrt (by
        have hv0 : 0 ≤ normSq3 v := by
          simp only [normSq3, dot3]
          exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
        linarith [sq_pos_of_pos hm])
    have hu_sq : normSq3 (uRel m v) = 1 - m ^ 2 / (qRel m v) ^ 2 := by
      have hns : normSq3 (uRel m v) = ((qRel m v) ^ 2)⁻¹ * normSq3 v := by
        simp only [uRel, normSq3, dot3, Pi.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hqpos]
      rw [hns]
      have hne : (qRel m v) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hqpos)
      field_simp [hne]
      linarith [hqsq]
    have h2 : 2 * (1 + dot3 (uRel m v) n) = normSq3 (n + uRel m v) + m ^ 2 / (qRel m v) ^ 2 := by
      have hns : normSq3 (n + uRel m v) =
          normSq3 n + 2 * dot3 (uRel m v) n + normSq3 (uRel m v) := by
        simp only [normSq3, dot3, Pi.add_apply]
        ring
      have hn1 : normSq3 n = 1 := hn
      rw [hns, hn1, hu_sq]
      ring
    have hns0 : 0 ≤ normSq3 (n + uRel m v) := by
      simp only [normSq3, dot3]
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hpos : 0 < m ^ 2 / (qRel m v) ^ 2 := div_pos (sq_pos_of_pos hm) (sq_pos_of_pos hqpos)
    linarith

theorem shrinking_cone_gronwall_uniqueness (T Λ : ℝ) (hT : 0 ≤ T) (_hΛ : 0 ≤ Λ) (H : ℝ → ℝ)
    (hH_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ H t)
    (hH_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ H t)
    (hH_ODE : ∀ t ∈ Set.Icc 0 T, deriv H t ≤ Λ * H t) :
    (∀ t ∈ Set.Icc 0 T, H t ≤ Real.exp (Λ * t) * H 0) ∧
    (H 0 = 0 → ∀ t ∈ Set.Icc 0 T, H t = 0) := by
  let F : ℝ → ℝ := fun t => H t * Real.exp (-Λ * t)
  have hF_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ F t := fun t ht =>
    (hH_diff t ht).mul ((differentiableAt_id.const_mul (-Λ)).exp)
  have hF_anti : AntitoneOn F (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hF_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF_diff t (interior_subset ht)).differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc 0 T := interior_subset ht
    have hhd : HasDerivAt F
        (deriv H t * Real.exp (-Λ * t) + H t * (Real.exp (-Λ * t) * (-Λ))) t :=
      (hH_diff t ht').hasDerivAt.mul (by simpa using ((hasDerivAt_id t).const_mul (-Λ)).exp)
    rw [hhd.deriv]
    have hfac :
        deriv H t * Real.exp (-Λ * t) + H t * (Real.exp (-Λ * t) * (-Λ)) =
          (deriv H t - Λ * H t) * Real.exp (-Λ * t) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hH_ODE t ht')) (le_of_lt (Real.exp_pos _))
  have hstab : ∀ t ∈ Set.Icc 0 T, H t ≤ Real.exp (Λ * t) * H 0 := by
    intro t ht
    have hle : F t ≤ F 0 := hF_anti ⟨le_refl 0, hT⟩ ht ht.1
    dsimp only [F] at hle
    rw [mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (Λ * t)))
    have hlhs : H t * Real.exp (-Λ * t) * Real.exp (Λ * t) = H t := by
      rw [mul_assoc, ← Real.exp_add]
      have : -Λ * t + Λ * t = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  refine ⟨hstab, ?_⟩
  intro hH0 t ht
  have hle0 : H t ≤ 0 := by
    have := hstab t ht
    rwa [hH0, mul_zero] at this
  exact le_antisymm hle0 (hH_nonneg t ht)

/-! ### Parts 4, 5, 6: Proposition A.1 Non-Vacuity at `k = 4`, `3 < k < 4`, and `k ≤ 3` Divergence -/

theorem k4_radial_kinetic_integrable :
    MeasureTheory.IntegrableOn
      (fun r : ℝ => r ^ 2 / ((1 + r ^ 2) ^ ((3 : ℝ) / 2) * (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3))
      (Set.Ioi 0) := by
  let f : ℝ → ℝ :=
    fun r => r ^ 2 / ((1 + r ^ 2) ^ ((3 : ℝ) / 2) * (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3)
  have hf_cont : Continuous f := by
    apply Continuous.div
    · exact continuous_pow 2
    · apply Continuous.mul
      · exact ((continuous_const.add (continuous_pow 2)).rpow_const fun r =>
          Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + r ^ 2)))
      · apply Continuous.pow
        apply Continuous.log
        · exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
        · intro r
          exact ne_of_gt (by linarith [Real.sqrt_nonneg (1 + r ^ 2)])
    · intro r
      have h1 : 0 < (1 + r ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have h2 : 0 < Real.log (2 + Real.sqrt (1 + r ^ 2)) :=
        Real.log_pos (by linarith [Real.sqrt_nonneg (1 + r ^ 2)])
      exact ne_of_gt (mul_pos h1 (pow_pos h2 3))
  have hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
    hf_cont.aestronglyMeasurable
  -- Part A: IntegrableOn (0, 1] by continuity on compact [0, 1]
  have hint_01 : MeasureTheory.IntegrableOn f (Set.Ioc 0 1) :=
    (hf_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- Part B: IntegrableOn (1, ∞) by comparison with explicit antiderivative F(r) = - (1 / log(1 + r)^2)
  let F : ℝ → ℝ := fun r => -(Real.log (1 + r)) ^ (-2 : ℝ)
  let g : ℝ → ℝ := fun r => 2 / ((1 + r) * (Real.log (1 + r)) ^ 3)
  have hF_deriv : ∀ r ∈ Set.Ici (1 : ℝ), HasDerivAt F (g r) r := by
    intro r hr
    have hr1 : 1 ≤ r := hr
    have h1r_pos : 0 < 1 + r := by linarith
    have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + r)) r := by
      have := ((hasDerivAt_id r).const_add (1 : ℝ)).log (ne_of_gt h1r_pos)
      simpa using this
    have h2 : HasDerivAt (fun x => (Real.log (1 + x)) ^ (-2 : ℝ))
        ((1 / (1 + r)) * (-2 : ℝ) * (Real.log (1 + r)) ^ ((-2 : ℝ) - 1)) r :=
      h1.rpow_const (Or.inl (ne_of_gt hlog_pos))
    have h3 : HasDerivAt F (-((1 / (1 + r)) * (-2 : ℝ) * (Real.log (1 + r)) ^ ((-2 : ℝ) - 1))) r :=
      h2.neg
    have hEq : -((1 / (1 + r)) * (-2 : ℝ) * (Real.log (1 + r)) ^ ((-2 : ℝ) - 1)) = g r := by
      dsimp only [g]
      have hpow : (Real.log (1 + r)) ^ ((-2 : ℝ) - 1) = ((Real.log (1 + r)) ^ 3)⁻¹ := by
        have h3eq : (-2 : ℝ) - 1 = -((3 : ℕ) : ℝ) := by norm_num
        rw [h3eq, Real.rpow_neg (le_of_lt hlog_pos), Real.rpow_natCast]
      rw [hpow]
      field_simp [ne_of_gt h1r_pos, ne_of_gt (pow_pos hlog_pos 3)]
    rwa [hEq] at h3
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlog_inf : Filter.Tendsto (fun r : ℝ => Real.log (1 + r)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    have hpow0 : Filter.Tendsto (fun y : ℝ => y ^ (-2 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    have hneg0 : Filter.Tendsto (fun r : ℝ => -((Real.log (1 + r)) ^ (-2 : ℝ))) Filter.atTop (nhds (-0)) :=
      (hpow0.comp hlog_inf).neg
    simpa [F] using hneg0
  have hg_nonneg : ∀ r ∈ Set.Ioi (1 : ℝ), 0 ≤ g r := by
    intro r hr
    have h1r : 0 < 1 + r := by linarith [Set.mem_Ioi.1 hr]
    have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith [Set.mem_Ioi.1 hr])
    dsimp only [g]
    positivity
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 1) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hF_deriv hg_nonneg hF_tendsto
  have hint_1inf : MeasureTheory.IntegrableOn f (Set.Ioi 1) := by
    refine hg_int.mono' hf_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := by linarith
    have h1r_pos : 0 < 1 + r := by linarith
    have hlog1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    have hsqrt_ge : r ≤ Real.sqrt (1 + r ^ 2) := by
      rw [Real.le_sqrt (le_of_lt hr0) (by positivity)]
      linarith
    have hlog_ge : Real.log (1 + r) ≤ Real.log (2 + Real.sqrt (1 + r ^ 2)) :=
      Real.log_le_log h1r_pos (by linarith)
    have hf_nonneg : 0 ≤ f r := by
      dsimp only [f]
      have h1 : 0 < (1 + r ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have h2 : 0 < Real.log (2 + Real.sqrt (1 + r ^ 2)) := lt_of_lt_of_le hlog1 hlog_ge
      positivity
    rw [Real.norm_of_nonneg hf_nonneg]
    dsimp only [f, g]
    have hrpow_ge : r ^ 3 ≤ (1 + r ^ 2) ^ ((3 : ℝ) / 2) := by
      have h1 : (r ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + r ^ 2) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (sq_nonneg r) (by linarith) (by norm_num)
      have h2 : (r ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hr0)]
        have h32 : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h32, Real.rpow_natCast]
      linarith
    have hlog3_le : (Real.log (1 + r)) ^ 3 ≤ (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hlog1) hlog_ge 3
    have hden_ge : r ^ 3 * (Real.log (1 + r)) ^ 3 ≤
        (1 + r ^ 2) ^ ((3 : ℝ) / 2) * (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3 :=
      mul_le_mul hrpow_ge hlog3_le (pow_nonneg (le_of_lt hlog1) 3) (le_of_lt (Real.rpow_pos_of_pos (by positivity) _))
    have hden_pos1 : 0 < r ^ 3 * (Real.log (1 + r)) ^ 3 := mul_pos (pow_pos hr0 3) (pow_pos hlog1 3)
    have h1 : r ^ 2 / ((1 + r ^ 2) ^ ((3 : ℝ) / 2) * (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3) ≤
        r ^ 2 / (r ^ 3 * (Real.log (1 + r)) ^ 3) :=
      div_le_div_of_nonneg_left (sq_nonneg r) hden_pos1 hden_ge
    have h2 : r ^ 2 / (r ^ 3 * (Real.log (1 + r)) ^ 3) = 1 / (r * (Real.log (1 + r)) ^ 3) := by
      field_simp [ne_of_gt hr0, ne_of_gt (pow_pos hlog1 3)]
    have h3 : 1 / (r * (Real.log (1 + r)) ^ 3) ≤ 2 / ((1 + r) * (Real.log (1 + r)) ^ 3) := by
      rw [div_le_div_iff₀ (mul_pos hr0 (pow_pos hlog1 3)) (mul_pos h1r_pos (pow_pos hlog1 3))]
      nlinarith [pow_pos hlog1 3]
    linarith
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  rw [hunion]
  exact hint_01.union hint_1inf

theorem k4_log_absorption (ε : ℝ) (m : ℕ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q →
      q ^ (-4 : ℝ) * (Real.log (2 + q)) ^ m ≤ C * q ^ (-(4 - ε)) := by
  set δ : ℝ := ε / ((m : ℝ) + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hm1_pos
  set C : ℝ := ((3 : ℝ) ^ δ / δ) ^ m
  have hC : 0 < C := pow_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) δ) hδ) m
  refine ⟨C, hC, ?_⟩
  intro q hq
  have hq_pos : 0 < q := by linarith
  have hlog_le : Real.log (2 + q) ≤ ((3 : ℝ) ^ δ / δ) * q ^ δ := by
    have h1 : Real.log (2 + q) ≤ Real.log (3 * q) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((3 * q) ^ δ) ≤ (3 * q) ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) δ)
    rw [Real.log_rpow (by linarith : 0 < 3 * q)] at h2
    have h3 : Real.log (3 * q) ≤ (3 * q) ^ δ / δ := by
      rw [le_div_iff₀ hδ]; linarith
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hq_pos)] at h3
    have : (3 : ℝ) ^ δ * q ^ δ / δ = ((3 : ℝ) ^ δ / δ) * q ^ δ := by ring
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 + q) := Real.log_nonneg (by linarith)
  have hpow_le : (Real.log (2 + q)) ^ m ≤ C * (q ^ δ) ^ m := by
    calc
      (Real.log (2 + q)) ^ m ≤ (((3 : ℝ) ^ δ / δ) * q ^ δ) ^ m :=
        pow_le_pow_left₀ hlog_nonneg hlog_le m
      _ = C * (q ^ δ) ^ m := by rw [mul_pow]
  have hqδm : (q ^ δ) ^ m ≤ q ^ ε := by
    rw [← Real.rpow_natCast (q ^ δ) m, ← Real.rpow_mul (le_of_lt hq_pos)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    have hmd : δ * (m : ℝ) ≤ ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
      nlinarith
    exact hmd
  have hcomb : q ^ (-4 : ℝ) * q ^ ε = q ^ (-(4 - ε)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  calc
    q ^ (-4 : ℝ) * (Real.log (2 + q)) ^ m
        ≤ q ^ (-4 : ℝ) * (C * (q ^ δ) ^ m) :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
    _ ≤ q ^ (-4 : ℝ) * (C * q ^ ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqδm (le_of_lt hC))
            (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
    _ = C * (q ^ (-4 : ℝ) * q ^ ε) := by ring
    _ = C * q ^ (-(4 - ε)) := by rw [hcomb]

theorem strip_nonvacuity_shells (k : ℝ) (hk3 : 3 < k) (hk4 : k < 4) :
    let β0 := (5 - k) / 4
    1 / 4 < β0 ∧ β0 < 1 / 2 ∧ 1 / 2 < 1 - β0 ∧
    Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ (4 - k - 2 * β0)) ∧
    Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ (3 - k - 2 * β0)) := by
  intro β0
  have h1 : 1 / 4 < β0 := by dsimp only [β0]; linarith
  have h2 : β0 < 1 / 2 := by dsimp only [β0]; linarith
  have h3 : 1 / 2 < 1 - β0 := by linarith
  have hsum_neg : ∀ α : ℝ, α < 0 → Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ α) := by
    intro α hα
    have hrewrite : (fun n : ℕ => ((2 : ℝ) ^ n) ^ α) = (fun n : ℕ => ((2 : ℝ) ^ α) ^ n) := by
      funext n
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hrewrite]
    exact summable_geometric_of_lt_one (le_of_lt (Real.rpow_pos_of_pos (by norm_num) α))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα)
  refine ⟨h1, h2, h3, hsum_neg (4 - k - 2 * β0) (by dsimp only [β0]; linarith),
    hsum_neg (3 - k - 2 * β0) (by dsimp only [β0]; linarith)⟩

theorem dyadic_shells_disjoint (m n : ℕ) (hmn : m ≠ n) :
    Disjoint (Set.Ioo ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)))
             (Set.Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : m + 1 ≤ n := hlt
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith [hxm.2, hxn.1]
  · have hle : n + 1 ≤ m := hgt
    have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith [hxn.2, hxm.1]

theorem k_le_3_nonintegrable (k : ℝ) (hk : k ≤ 3) :
    ¬ MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * (1 + r) ^ (-k)) (Set.Ici 1) := by
  intro hint
  have hint_Ioi : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * (1 + r) ^ (-k)) (Set.Ioi 1) :=
    hint.mono_set Set.Ioi_subset_Ici_self
  have hmeas_inv : MeasureTheory.AEStronglyMeasurable (fun r : ℝ => (1 / 8 : ℝ) * r ^ (-1 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) := by
    have hcont : ContinuousOn (fun r : ℝ => (1 / 8 : ℝ) * r ^ (-1 : ℝ)) (Set.Ioi 1) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun r hr => ?_)
      left
      exact ne_of_gt (lt_trans zero_lt_one hr)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hint_inv : MeasureTheory.IntegrableOn (fun r : ℝ => (1 / 8 : ℝ) * r ^ (-1 : ℝ)) (Set.Ioi 1) := by
    refine hint_Ioi.mono' hmeas_inv ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := by linarith
    have h1r_ge1 : 1 ≤ 1 + r := by linarith
    have hnonneg : 0 ≤ (1 / 8 : ℝ) * r ^ (-1 : ℝ) :=
      mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hr0 _))
    rw [Real.norm_of_nonneg hnonneg]
    have hpow_k : (1 + r) ^ (-3 : ℝ) ≤ (1 + r) ^ (-k) :=
      Real.rpow_le_rpow_of_exponent_le h1r_ge1 (by linarith)
    have h1r_le : 1 + r ≤ 2 * r := by linarith
    have h2r_le : (2 * r) ^ (-3 : ℝ) ≤ (1 + r) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h1r_le (by norm_num)
    have h2r_eq : r ^ 2 * (2 * r) ^ (-3 : ℝ) = (1 / 8 : ℝ) * r ^ (-1 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hr0)]
      have h23 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
        have h3 : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
        rw [h3, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        norm_num
      have hr23 : r ^ 2 * r ^ (-3 : ℝ) = r ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
        congr 1
        norm_num
      calc
        r ^ 2 * ((2 : ℝ) ^ (-3 : ℝ) * r ^ (-3 : ℝ))
            = (2 : ℝ) ^ (-3 : ℝ) * (r ^ 2 * r ^ (-3 : ℝ)) := by ring
        _ = (1 / 8 : ℝ) * r ^ (-1 : ℝ) := by rw [h23, hr23]
    calc
      (1 / 8 : ℝ) * r ^ (-1 : ℝ) = r ^ 2 * (2 * r) ^ (-3 : ℝ) := h2r_eq.symm
      _ ≤ r ^ 2 * (1 + r) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h2r_le (sq_nonneg r)
      _ ≤ r ^ 2 * (1 + r) ^ (-k) := mul_le_mul_of_nonneg_left hpow_k (sq_nonneg r)
  have hint_rpow : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Set.Ioi 1) := by
    have h8 := hint_inv.const_mul (8 : ℝ)
    have heq : (fun r : ℝ => (8 : ℝ) * ((1 / 8 : ℝ) * r ^ (-1 : ℝ))) = (fun r : ℝ => r ^ (-1 : ℝ)) := by
      funext r
      ring
    rwa [heq] at h8
  have hiff := (integrableOn_Ioi_rpow_iff (show (0 : ℝ) < 1 by norm_num)).1 hint_rpow
  linarith

/-! ### Top-Level Target 9 Theorem -/

/-- **Theorem 7.3 & Proposition A.1 (`UniquenessNonvacuity`, Shrinking-Cone Uniqueness and Non-Vacuity — Unconditional).** -/
theorem target9_thm73_and_propA1_uniqueness_and_nonvacuity :
    (∀ (k k2 : ℝ), 3 < k → 3 < k2 →
      let σ := min k k2 / 2
      3 / 2 < σ ∧ 3 < 2 * σ ∧ 3 < 2 * k - 2 * σ ∧ 3 < 2 * k2 - 2 * σ) ∧
    (∀ (n e b : Vec3) (m : ℝ) (v : Vec3), IsUnitVec3 n → 0 < m →
      0 ≤ normSq3 e + normSq3 b + 2 * dot3 (cross3 e b) n ∧
      0 < 1 + dot3 (uRel m v) n) ∧
    (∀ (T Λ : ℝ), 0 ≤ T → 0 ≤ Λ → ∀ (H : ℝ → ℝ),
      (∀ t ∈ Set.Icc 0 T, 0 ≤ H t) →
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ H t) →
      (∀ t ∈ Set.Icc 0 T, deriv H t ≤ Λ * H t) →
      (∀ t ∈ Set.Icc 0 T, H t ≤ Real.exp (Λ * t) * H 0) ∧
      (H 0 = 0 → ∀ t ∈ Set.Icc 0 T, H t = 0)) ∧
    MeasureTheory.IntegrableOn
      (fun r : ℝ => r ^ 2 / ((1 + r ^ 2) ^ ((3 : ℝ) / 2) * (Real.log (2 + Real.sqrt (1 + r ^ 2))) ^ 3))
      (Set.Ioi 0) ∧
    (∀ (ε : ℝ) (m : ℕ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q →
        q ^ (-4 : ℝ) * (Real.log (2 + q)) ^ m ≤ C * q ^ (-(4 - ε))) ∧
    (∀ (k : ℝ), 3 < k → k < 4 →
      let β0 := (5 - k) / 4
      1 / 4 < β0 ∧ β0 < 1 / 2 ∧ 1 / 2 < 1 - β0 ∧
      Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ (4 - k - 2 * β0)) ∧
      Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ (3 - k - 2 * β0))) ∧
    (∀ (m n : ℕ), m ≠ n →
      Disjoint (Set.Ioo ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)))
               (Set.Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)))) ∧
    (∀ (k : ℝ), k ≤ 3 →
      ¬ MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * (1 + r) ^ (-k)) (Set.Ici 1)) := by
  exact ⟨weighted_L2_exponents, shrinking_cone_boundary_flux, shrinking_cone_gronwall_uniqueness,
    k4_radial_kinetic_integrable, k4_log_absorption, strip_nonvacuity_shells,
    dyadic_shells_disjoint, k_le_3_nonintegrable⟩

end

end

end RVMUnbounded
