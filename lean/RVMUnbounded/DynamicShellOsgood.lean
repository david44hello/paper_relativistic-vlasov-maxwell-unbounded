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
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 6.3: Dynamic Dyadic Shell Sums, Linear Grönwall (`k > 4`), Osgood–Grönwall (`k = 4`), and `C^m` Induction

Unconditional proofs of three dynamic dyadic shell summation bounds (`k > 4`, `k = 4`, and
weighted `√(M / P_j)` for `k ≥ 4`), scalar linear Grönwall closure (`k > 4`), Osgood–Grönwall
closure (`k = 4`, `M(t) ≤ 4^{exp(C t)}`), and Theorem 6.4 scalar linear integral-Grönwall closure
used in *3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.
-/

namespace RVMUnbounded

@[expose] public section

noncomputable section

open scoped BigOperators

/-! ### Geometric Finite Sum Helper on `Finset.Icc 1 J` -/

theorem geom_sum_Icc_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, r ^ j ≤ r / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  have hmul : (∑ j ∈ Finset.Icc 1 J, r ^ j) * (1 - r) ≤ r := by
    cases J with
    | zero =>
      simp [hr0]
    | succ m =>
      have htel : (∑ j ∈ Finset.Icc 1 (m + 1), r ^ j) * (1 - r) = r - r ^ (m + 2) := by
        induction m with
        | zero =>
          simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, pow_one]
          ring
        | succ k ihk =>
          have hs : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnm : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
          rw [hs, Finset.sum_insert hnm, add_mul, ihk]
          ring
      rw [htel]
      have hpow_nonneg : 0 ≤ r ^ (m + 2) := pow_nonneg hr0 (m + 2)
      linarith
  exact (le_div_iff₀ h1mr).2 hmul

/-! ### Parts 1, 2, 3: Dynamic Dyadic Shell Sums -/

theorem dynamic_shell_sum_k_gt_4 (k P0 : ℝ) (J : ℕ) (hk : 4 < k) (hP0 : 1 ≤ P0) :
    ∑ j ∈ Finset.Icc 1 J, ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤ P0 ^ (4 - k) / ((2 : ℝ) ^ (k - 4) - 1) := by
  have hP0pos : 0 < P0 := by linarith
  set r : ℝ := (2 : ℝ) ^ (4 - k)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ j * P0) ^ (4 - k) = P0 ^ (4 - k) * r ^ j := by
    intro j
    rw [Real.mul_rpow (by positivity) (le_of_lt hP0pos)]
    have h2 : ((2 : ℝ) ^ j) ^ (4 - k) = r ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [h2, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum := geom_sum_Icc_one_le (le_of_lt hr_pos) hr_lt J
  have hP0_rpow_pos : 0 < P0 ^ (4 - k) := Real.rpow_pos_of_pos hP0pos _
  have hident : r / (1 - r) = 1 / ((2 : ℝ) ^ (k - 4) - 1) := by
    have hinv : r * (2 : ℝ) ^ (k - 4) = 1 := by
      dsimp only [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : (4 - k) + (k - 4) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hden1 : 0 < 1 - r := sub_pos.2 hr_lt
    have hden2 : 0 < (2 : ℝ) ^ (k - 4) - 1 :=
      sub_pos.2 (Real.one_lt_rpow (by norm_num) (by linarith))
    rw [div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)]
    linarith [show r * ((2 : ℝ) ^ (k - 4) - 1) = r * (2 : ℝ) ^ (k - 4) - r by ring]
  calc
    P0 ^ (4 - k) * ∑ j ∈ Finset.Icc 1 J, r ^ j
        ≤ P0 ^ (4 - k) * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt hP0_rpow_pos)
    _ = P0 ^ (4 - k) * (1 / ((2 : ℝ) ^ (k - 4) - 1)) := by rw [hident]
    _ = P0 ^ (4 - k) / ((2 : ℝ) ^ (k - 4) - 1) := by ring

theorem dynamic_shell_count_k_eq_4 (P0 M : ℝ) (J : ℕ)
    (hP0 : 1 ≤ P0) (_hM : 2 ≤ M) (hJM : (2 : ℝ) ^ J * P0 ≤ M) :
    ∑ j ∈ Finset.Icc 1 J, ((2 : ℝ) ^ j * P0) ^ ((4 : ℝ) - 4) = (J : ℝ) ∧
    (J : ℝ) ≤ Real.log (2 + M) / Real.log 2 := by
  constructor
  · simp
  · have h2J_le : (2 : ℝ) ^ J ≤ 2 + M := by
      have h1 : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ J * P0 :=
        le_mul_of_one_le_right (by positivity) hP0
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((2 : ℝ) ^ J) ≤ Real.log (2 + M) :=
      Real.log_le_log (by positivity) h2J_le
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ hlog2_pos).2 hlog_le

theorem dynamic_shell_sqrt_weighted_sum (k P0 M : ℝ) (J : ℕ)
    (hk : 4 ≤ k) (hP0 : 1 ≤ P0) (hM : 0 ≤ M) :
    ∑ j ∈ Finset.Icc 1 J,
      Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤
      Real.sqrt M * P0 ^ (-(1 : ℝ) / 2) / (Real.sqrt 2 - 1) := by
  have hP0pos : 0 < P0 := by linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := inv_pos.2 hsqrt2_pos
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt1
  have hterm_le : ∀ j ∈ Finset.Icc 1 J,
      Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤
        (Real.sqrt M * P0 ^ (-(1 : ℝ) / 2)) * r ^ j := by
    intro j _hj
    have h2jP0_ge1 : 1 ≤ (2 : ℝ) ^ j * P0 := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    have hrpow_le1 : ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h2jP0_ge1 (by linarith)
    have hsqrt_pow2 : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
      have hsq : ((Real.sqrt 2) ^ j) ^ 2 = (2 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [← hsq, Real.sqrt_sq (pow_nonneg (le_of_lt hsqrt2_pos) j)]
    have hsqrt_eq :
        Real.sqrt (M / ((2 : ℝ) ^ j * P0)) = (Real.sqrt M * P0 ^ (-(1 : ℝ) / 2)) * r ^ j := by
      rw [Real.sqrt_div hM, Real.sqrt_mul (by positivity), hsqrt_pow2]
      have hP0_half : P0 ^ (-(1 : ℝ) / 2) = (Real.sqrt P0)⁻¹ := by
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hP0pos),
          ← Real.sqrt_eq_rpow]
      rw [hP0_half]
      dsimp only [r]
      rw [inv_pow]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hP0pos), ne_of_gt (pow_pos hsqrt2_pos j)]
    calc
      Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * ((2 : ℝ) ^ j * P0) ^ (4 - k)
          ≤ Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt M * P0 ^ (-(1 : ℝ) / 2)) * r ^ j := by rw [mul_one, hsqrt_eq]
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 J,
        Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤
        (Real.sqrt M * P0 ^ (-(1 : ℝ) / 2)) * ∑ j ∈ Finset.Icc 1 J, r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hgeom := geom_sum_Icc_one_le (le_of_lt hr_pos) hr_lt J
  have hident : r / (1 - r) = 1 / (Real.sqrt 2 - 1) := by
    have hden1 : 0 < 1 - r := sub_pos.2 hr_lt
    have hden2 : 0 < Real.sqrt 2 - 1 := sub_pos.2 hsqrt2_gt1
    rw [div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)]
    dsimp only [r]
    field_simp [ne_of_gt hsqrt2_pos]
  have hpref_nonneg : 0 ≤ Real.sqrt M * P0 ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hP0pos _))
  calc
    ∑ j ∈ Finset.Icc 1 J,
        Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * ((2 : ℝ) ^ j * P0) ^ (4 - k)
        ≤ (Real.sqrt M * P0 ^ (-(1 : ℝ) / 2)) * (r / (1 - r)) :=
          le_trans hsum_le (mul_le_mul_of_nonneg_left hgeom hpref_nonneg)
    _ = (Real.sqrt M * P0 ^ (-(1 : ℝ) / 2)) * (1 / (Real.sqrt 2 - 1)) := by rw [hident]
    _ = Real.sqrt M * P0 ^ (-(1 : ℝ) / 2) / (Real.sqrt 2 - 1) := by ring

/-! ### Parts 4, 5, 6: Linear Grönwall (`k > 4`), Osgood–Grönwall (`k = 4`), and `C^m` Integral Grönwall -/

theorem linear_gronwall_from_two (T C : ℝ) (hT : 0 ≤ T) (_hC : 0 ≤ C) (M : ℝ → ℝ)
    (hM0 : M 0 = 2)
    (hMdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ M t)
    (hMODE : ∀ t ∈ Set.Icc 0 T, deriv M t ≤ C * M t) :
    ∀ t ∈ Set.Icc 0 T, M t ≤ 2 * Real.exp (C * t) := by
  let F : ℝ → ℝ := fun t => M t * Real.exp (-C * t)
  have hF_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ F t := fun t ht =>
    (hMdiff t ht).mul ((differentiableAt_id.const_mul (-C)).exp)
  have hF_anti : AntitoneOn F (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hF_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF_diff t (interior_subset ht)).differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc 0 T := interior_subset ht
    have hhd : HasDerivAt F
        (deriv M t * Real.exp (-C * t) + M t * (Real.exp (-C * t) * (-C))) t :=
      (hMdiff t ht').hasDerivAt.mul (by simpa using ((hasDerivAt_id t).const_mul (-C)).exp)
    rw [hhd.deriv]
    have hfac :
        deriv M t * Real.exp (-C * t) + M t * (Real.exp (-C * t) * (-C)) =
          (deriv M t - C * M t) * Real.exp (-C * t) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hMODE t ht')) (le_of_lt (Real.exp_pos _))
  intro t ht
  have hle : F t ≤ F 0 := hF_anti ⟨le_refl 0, hT⟩ ht ht.1
  dsimp only [F] at hle
  rw [hM0, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (C * t)))
  have hlhs : M t * Real.exp (-C * t) * Real.exp (C * t) = M t := by
    rw [mul_assoc, ← Real.exp_add]
    have : -C * t + C * t = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  linarith

theorem osgood_gronwall_k_eq_4 (T C : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (M : ℝ → ℝ)
    (hM0 : M 0 = 2)
    (hMge : ∀ t ∈ Set.Icc 0 T, 2 ≤ M t)
    (hMdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ M t)
    (hMODE : ∀ t ∈ Set.Icc 0 T, deriv M t ≤ C * M t * Real.log (2 + M t)) :
    ∀ t ∈ Set.Icc 0 T, M t ≤ (4 : ℝ) ^ (Real.exp (C * t)) := by
  let Lf : ℝ → ℝ := fun t => Real.log (2 + M t)
  let G : ℝ → ℝ := fun t => Lf t * Real.exp (-C * t)
  have h2M_pos : ∀ t ∈ Set.Icc 0 T, 0 < 2 + M t := fun t ht => by linarith [hMge t ht]
  have hLf_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ Lf t := fun t ht =>
    ((differentiableAt_const (2 : ℝ)).add (hMdiff t ht)).log (ne_of_gt (h2M_pos t ht))
  have hG_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ G t := fun t ht =>
    (hLf_diff t ht).mul ((differentiableAt_id.const_mul (-C)).exp)
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hG_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG_diff t (interior_subset ht)).differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc 0 T := interior_subset ht
    have h2pos := h2M_pos t ht'
    have hLf_hd : HasDerivAt Lf (deriv M t / (2 + M t)) t := by
      have hsum : HasDerivAt (fun x => 2 + M x) (deriv M t) t :=
        (hMdiff t ht').hasDerivAt.const_add (2 : ℝ)
      exact hsum.log (ne_of_gt h2pos)
    have hG_hd : HasDerivAt G
        ((deriv M t / (2 + M t)) * Real.exp (-C * t) + Lf t * (Real.exp (-C * t) * (-C))) t :=
      hLf_hd.mul (by simpa using ((hasDerivAt_id t).const_mul (-C)).exp)
    rw [hG_hd.deriv]
    have hfac :
        (deriv M t / (2 + M t)) * Real.exp (-C * t) + Lf t * (Real.exp (-C * t) * (-C)) =
          (deriv M t / (2 + M t) - C * Lf t) * Real.exp (-C * t) := by ring
    rw [hfac]
    have hLf_nonneg : 0 ≤ Lf t := Real.log_nonneg (by linarith [hMge t ht'])
    have hdiv_le : deriv M t / (2 + M t) ≤ C * Lf t := by
      rw [div_le_iff₀ h2pos]
      have hode := hMODE t ht'
      dsimp only [Lf]
      nlinarith [hMge t ht', hLf_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hdiv_le) (le_of_lt (Real.exp_pos _))
  intro t ht
  have hle : G t ≤ G 0 := hG_anti ⟨le_refl 0, hT⟩ ht ht.1
  dsimp only [G, Lf] at hle
  rw [hM0, mul_zero, Real.exp_zero, mul_one] at hle
  have h22 : (2 : ℝ) + 2 = 4 := by norm_num
  rw [h22] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (C * t)))
  have hlhs : Real.log (2 + M t) * Real.exp (-C * t) * Real.exp (C * t) = Real.log (2 + M t) := by
    rw [mul_assoc, ← Real.exp_add]
    have : -C * t + C * t = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hlog_le : Real.log (2 + M t) ≤ Real.log ((4 : ℝ) ^ (Real.exp (C * t))) := by
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2M_le : 2 + M t ≤ (4 : ℝ) ^ (Real.exp (C * t)) :=
    (Real.log_le_log_iff (h2M_pos t ht) (Real.rpow_pos_of_pos (by norm_num) _)).1 hlog_le
  linarith

theorem cm_integral_gronwall (T Cm : ℝ) (hT : 0 ≤ T) (hCm : 0 ≤ Cm) (G IG : ℝ → ℝ)
    (hIG0 : IG 0 = 0)
    (hIG : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ IG t ∧ deriv IG t = G t)
    (hbound : ∀ t ∈ Set.Icc 0 T, G t ≤ Cm * (1 + IG t)) :
    ∀ t ∈ Set.Icc 0 T, 1 + IG t ≤ Real.exp (Cm * t) ∧ G t ≤ Cm * Real.exp (Cm * t) := by
  let Q : ℝ → ℝ := fun t => 1 + IG t
  let F : ℝ → ℝ := fun t => Q t * Real.exp (-Cm * t)
  have hQ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ Q t :=
    fun t ht => (differentiableAt_const (1 : ℝ)).add (hIG t ht).1
  have hF_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ F t :=
    fun t ht => (hQ_diff t ht).mul ((differentiableAt_id.const_mul (-Cm)).exp)
  have hF_anti : AntitoneOn F (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hF_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF_diff t (interior_subset ht)).differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc 0 T := interior_subset ht
    have hQ_hd : HasDerivAt Q (G t) t := by
      have hd := (hIG t ht').1.hasDerivAt
      rw [(hIG t ht').2] at hd
      exact hd.const_add (1 : ℝ)
    have hF_hd : HasDerivAt F
        (G t * Real.exp (-Cm * t) + Q t * (Real.exp (-Cm * t) * (-Cm))) t :=
      hQ_hd.mul (by simpa using ((hasDerivAt_id t).const_mul (-Cm)).exp)
    rw [hF_hd.deriv]
    have hfac :
        G t * Real.exp (-Cm * t) + Q t * (Real.exp (-Cm * t) * (-Cm)) =
          (G t - Cm * Q t) * Real.exp (-Cm * t) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hbound t ht')) (le_of_lt (Real.exp_pos _))
  intro t ht
  have hle : F t ≤ F 0 := hF_anti ⟨le_refl 0, hT⟩ ht ht.1
  dsimp only [F, Q] at hle
  rw [hIG0, add_zero, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (Cm * t)))
  have hlhs : (1 + IG t) * Real.exp (-Cm * t) * Real.exp (Cm * t) = 1 + IG t := by
    rw [mul_assoc, ← Real.exp_add]
    have : -Cm * t + Cm * t = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have h1IG : 1 + IG t ≤ Real.exp (Cm * t) := by linarith
  exact ⟨h1IG, le_trans (hbound t ht) (mul_le_mul_of_nonneg_left h1IG hCm)⟩

/-! ### Top-Level Target 7 Theorem -/

/-- **Theorems 6.3 and 6.4 (`DynamicShellOsgood`, Dynamic Shell Sums, Grönwall, and Osgood–Grönwall — Unconditional).** -/
theorem target7_thm63_dynamic_shell_gronwall_and_osgood :
    (∀ (k P0 : ℝ) (J : ℕ), 4 < k → 1 ≤ P0 →
      ∑ j ∈ Finset.Icc 1 J, ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤ P0 ^ (4 - k) / ((2 : ℝ) ^ (k - 4) - 1)) ∧
    (∀ (P0 M : ℝ) (J : ℕ), 1 ≤ P0 → 2 ≤ M → (2 : ℝ) ^ J * P0 ≤ M →
      ∑ j ∈ Finset.Icc 1 J, ((2 : ℝ) ^ j * P0) ^ ((4 : ℝ) - 4) = (J : ℝ) ∧
      (J : ℝ) ≤ Real.log (2 + M) / Real.log 2) ∧
    (∀ (k P0 M : ℝ) (J : ℕ), 4 ≤ k → 1 ≤ P0 → 0 ≤ M →
      ∑ j ∈ Finset.Icc 1 J,
        Real.sqrt (M / ((2 : ℝ) ^ j * P0)) * ((2 : ℝ) ^ j * P0) ^ (4 - k) ≤
        Real.sqrt M * P0 ^ (-(1 : ℝ) / 2) / (Real.sqrt 2 - 1)) ∧
    (∀ (T C : ℝ), 0 ≤ T → 0 ≤ C → ∀ (M : ℝ → ℝ),
      M 0 = 2 →
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ M t) →
      (∀ t ∈ Set.Icc 0 T, deriv M t ≤ C * M t) →
      ∀ t ∈ Set.Icc 0 T, M t ≤ 2 * Real.exp (C * t)) ∧
    (∀ (T C : ℝ), 0 ≤ T → 0 ≤ C → ∀ (M : ℝ → ℝ),
      M 0 = 2 →
      (∀ t ∈ Set.Icc 0 T, 2 ≤ M t) →
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ M t) →
      (∀ t ∈ Set.Icc 0 T, deriv M t ≤ C * M t * Real.log (2 + M t)) →
      ∀ t ∈ Set.Icc 0 T, M t ≤ (4 : ℝ) ^ (Real.exp (C * t))) ∧
    (∀ (T Cm : ℝ), 0 ≤ T → 0 ≤ Cm → ∀ (G IG : ℝ → ℝ),
      IG 0 = 0 →
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ IG t ∧ deriv IG t = G t) →
      (∀ t ∈ Set.Icc 0 T, G t ≤ Cm * (1 + IG t)) →
      ∀ t ∈ Set.Icc 0 T, 1 + IG t ≤ Real.exp (Cm * t) ∧ G t ≤ Cm * Real.exp (Cm * t)) := by
  exact ⟨dynamic_shell_sum_k_gt_4, dynamic_shell_count_k_eq_4, dynamic_shell_sqrt_weighted_sum,
    linear_gronwall_from_two, osgood_gronwall_k_eq_4, cm_integral_gronwall⟩

end

end

end RVMUnbounded
