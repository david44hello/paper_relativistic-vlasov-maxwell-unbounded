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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 6.2: Momentum-Scale Characteristic Jacobian Damping (Lemma 6.2)

Unconditional proofs of the velocity-Jacobian action bound, high-momentum floor preservation,
and all three characteristic ODE Grönwall regimes (low, intermediate `√(M/P)`, and high
`P ≥ M/2`) for differentiable scalar majorants `(Z_X, Z_V)` in Lemma 6.2 of
*3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.
-/

namespace RVMUnbounded

@[expose] public section

noncomputable section

/-! ### Helper Lemmas on `Vec3` Norms, `qRel`, and General Non-Autonomous Grönwall -/

private theorem normSq3_nonneg (x : Vec3) : 0 ≤ normSq3 x := by
  simp only [normSq3, dot3]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem norm3_nonneg (x : Vec3) : 0 ≤ norm3 x :=
  Real.sqrt_nonneg _

private theorem norm3_sq (x : Vec3) : (norm3 x) ^ 2 = normSq3 x :=
  Real.sq_sqrt (normSq3_nonneg x)

private theorem normSq3_smul (c : ℝ) (x : Vec3) : normSq3 (c • x) = c ^ 2 * normSq3 x := by
  simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul]
  ring

private theorem norm3_smul (c : ℝ) (x : Vec3) : norm3 (c • x) = |c| * norm3 x := by
  simp only [norm3, normSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem dot3_sq_le (x y : Vec3) : (dot3 x y) ^ 2 ≤ normSq3 x * normSq3 y := by
  simp only [dot3, normSq3]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
             sq_nonneg (x 0 * y 2 - x 2 * y 0),
             sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private theorem dot3_le_mul_norm3 (x y : Vec3) : dot3 x y ≤ norm3 x * norm3 y := by
  have h1 : (dot3 x y) ^ 2 ≤ (norm3 x * norm3 y) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq]
    exact dot3_sq_le x y
  have h2 : 0 ≤ norm3 x * norm3 y := mul_nonneg (norm3_nonneg x) (norm3_nonneg y)
  nlinarith [sq_nonneg (dot3 x y)]

private theorem normSq3_add (x y : Vec3) : normSq3 (x + y) = normSq3 x + 2 * dot3 x y + normSq3 y := by
  simp only [normSq3, dot3, Pi.add_apply]
  ring

private theorem norm3_sub_comm (x y : Vec3) : norm3 (x - y) = norm3 (y - x) := by
  simp only [norm3, normSq3, dot3, Pi.sub_apply]
  congr 1
  ring

private theorem qRel_pos {m : ℝ} (hm : 0 < m) (v : Vec3) : 0 < qRel m v := by
  simp only [qRel]
  exact Real.sqrt_pos.2 (by linarith [sq_pos_of_pos hm, normSq3_nonneg v])

private theorem qRel_sq {m : ℝ} (hm : 0 < m) (v : Vec3) : (qRel m v) ^ 2 = m ^ 2 + normSq3 v := by
  simp only [qRel]
  exact Real.sq_sqrt (by linarith [sq_pos_of_pos hm, normSq3_nonneg v])

private theorem norm3_le_qRel {m : ℝ} (hm : 0 < m) (v : Vec3) : norm3 v ≤ qRel m v := by
  simp only [norm3, qRel]
  exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hm])

private theorem normSq3_uRel_lt_one {m : ℝ} (hm : 0 < m) (v : Vec3) : normSq3 (uRel m v) < 1 := by
  simp only [uRel, normSq3_smul, inv_pow, qRel_sq hm v]
  have hden : 0 < m ^ 2 + normSq3 v := by linarith [sq_pos_of_pos hm, normSq3_nonneg v]
  have hlt : normSq3 v < m ^ 2 + normSq3 v := by linarith [sq_pos_of_pos hm]
  rw [inv_mul_lt_iff₀ hden]
  linarith

/-- Part 1 of Lemma 6.2: velocity Jacobian action bound `|D_v u_α(v)[w]| ≤ |w| / q_α(v)`. -/
theorem velDerivApply_norm_le {m : ℝ} (hm : 0 < m) (v w : Vec3) :
    norm3 (velDerivApply m v w) ≤ norm3 w / qRel m v := by
  have hq : 0 < qRel m v := qRel_pos hm v
  have hu : normSq3 (uRel m v) < 1 := normSq3_uRel_lt_one hm v
  have hproj_sq : normSq3 (w - (dot3 (uRel m v) w) • uRel m v) ≤ normSq3 w := by
    have hexp :
        normSq3 (w - (dot3 (uRel m v) w) • uRel m v) =
          normSq3 w - (2 - normSq3 (uRel m v)) * (dot3 (uRel m v) w) ^ 2 := by
      simp only [normSq3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    have hcoeff : 0 ≤ 2 - normSq3 (uRel m v) := by linarith
    have hsq : 0 ≤ (dot3 (uRel m v) w) ^ 2 := sq_nonneg _
    nlinarith
  have hproj : norm3 (w - (dot3 (uRel m v) w) • uRel m v) ≤ norm3 w :=
    Real.sqrt_le_sqrt hproj_sq
  rw [velDerivApply, norm3_smul, abs_of_pos (inv_pos.2 hq), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hproj (inv_nonneg.2 (le_of_lt hq))

/-- Exact 1-Lipschitz inequality for `qRel m`: `q_α(v) ≤ q_α(V) + |V - v|`. -/
theorem qRel_le_add_norm3_sub {m : ℝ} (hm : 0 < m) (v V : Vec3) :
    qRel m v ≤ qRel m V + norm3 (V - v) := by
  have hsq : (qRel m v) ^ 2 ≤ (qRel m V + norm3 (V - v)) ^ 2 := by
    have hv_eq : v = V + (v - V) := by ext i; simp
    have hns : normSq3 v = normSq3 V + 2 * dot3 V (v - V) + normSq3 (v - V) := by
      conv_lhs => rw [hv_eq]
      exact normSq3_add V (v - V)
    have hdot : dot3 V (v - V) ≤ norm3 V * norm3 (V - v) := by
      have := dot3_le_mul_norm3 V (v - V)
      rwa [norm3_sub_comm] at this
    have hcomm : norm3 (v - V) = norm3 (V - v) := norm3_sub_comm v V
    have hns_comm : normSq3 (v - V) = (norm3 (V - v)) ^ 2 := by
      rw [← hcomm, norm3_sq]
    have hV_le : norm3 V ≤ qRel m V := norm3_le_qRel hm V
    rw [qRel_sq hm v, hns, hns_comm]
    have hqV_sq : (qRel m V) ^ 2 = m ^ 2 + normSq3 V := qRel_sq hm V
    have hnonneg : 0 ≤ norm3 (V - v) := norm3_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hV_le hnonneg]
  have h1 : 0 ≤ qRel m v := le_of_lt (qRel_pos hm v)
  have h2 : 0 ≤ qRel m V + norm3 (V - v) := by linarith [qRel_pos hm V, norm3_nonneg (V - v)]
  nlinarith

/-- Part 2 of Lemma 6.2 (stronger `2 * D` version): high-momentum floor `q_α(V) ≥ q_α(v) / 2`. -/
theorem high_momentum_floor_twoD {m mMax D : ℝ} (hm : 0 < m) (hmMax : m ≤ mMax) (_hD : 0 ≤ D)
    (v V : Vec3) (hqv : 4 * (mMax + 1 + D) ≤ qRel m v) (hdisp : norm3 (V - v) ≤ 2 * D) :
    qRel m v / 2 ≤ qRel m V := by
  have hlip := qRel_le_add_norm3_sub hm v V
  linarith

/-- General non-autonomous differential Grönwall lemma on `[0, t]`. -/
private theorem gronwall_ode_general {t : ℝ} (_ht : 0 ≤ t) (Q A : ℝ → ℝ)
    (hQ_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Q u)
    (hA_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ A u)
    (hODE : ∀ u ∈ Set.Icc 0 t, deriv Q u ≤ deriv A u * Q u) :
    ∀ u ∈ Set.Icc 0 t, Q u ≤ Q 0 * Real.exp (A u - A 0) := by
  let F : ℝ → ℝ := fun u => Q u * Real.exp (-A u)
  have hF_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ F u := by
    intro u hu
    exact (hQ_diff u hu).mul ((hA_diff u hu).neg.exp)
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    fun u hu => (hF_diff u hu).continuousAt.continuousWithinAt
  have hF_deriv_nonpos : ∀ u ∈ interior (Set.Icc 0 t), deriv F u ≤ 0 := by
    intro u hu
    have hu' : u ∈ Set.Icc 0 t := interior_subset hu
    have hQ := hQ_diff u hu'
    have hA := hA_diff u hu'
    have hExp : HasDerivAt (fun x => Real.exp (-A x)) (Real.exp (-A u) * (-deriv A u)) u := by
      simpa using (hA.hasDerivAt.neg).exp
    have hF_hd : HasDerivAt F
        (deriv Q u * Real.exp (-A u) + Q u * (Real.exp (-A u) * (-deriv A u))) u :=
      hQ.hasDerivAt.mul hExp
    rw [hF_hd.deriv]
    have hfac :
        deriv Q u * Real.exp (-A u) + Q u * (Real.exp (-A u) * (-deriv A u)) =
          (deriv Q u - deriv A u * Q u) * Real.exp (-A u) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hODE u hu')) (le_of_lt (Real.exp_pos _))
  have hF_anti : AntitoneOn F (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hF_cont
      (fun u hu => (hF_diff u (interior_subset hu)).differentiableWithinAt)
      hF_deriv_nonpos
  intro u hu
  have hle : F u ≤ F 0 := hF_anti ⟨le_refl 0, _ht⟩ hu hu.1
  dsimp only [F] at hle
  have hpos : 0 < Real.exp (A u) := Real.exp_pos (A u)
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
  have hlhs : Q u * Real.exp (-A u) * Real.exp (A u) = Q u := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hrhs : Q 0 * Real.exp (-A 0) * Real.exp (A u) = Q 0 * Real.exp (A u - A 0) := by
    rw [mul_assoc, ← Real.exp_add, sub_eq_neg_add]
  linarith

private theorem monotone_of_deriv_nonneg_Icc {t : ℝ} (_ht : 0 ≤ t) (f : ℝ → ℝ)
    (hf_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ f u)
    (hf_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ deriv f u) :
    MonotoneOn f (Set.Icc 0 t) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun u hu => (hf_diff u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf_diff u (interior_subset hu)).differentiableWithinAt)
    (fun u hu => hf_nonneg u (interior_subset hu))

/-! ### Parts 3, 4, 5: Lemma 6.2(1), (2), and (3) Characteristic ODE Bounds -/

theorem lem62_low_momenta (t mMin C1 M : ℝ) (L IL Z_X Z_V : ℝ → ℝ)
    (ht : 0 ≤ t) (hmMin : 0 < mMin) (hC1 : 1 ≤ C1) (_hM : 2 ≤ M)
    (hIL0 : IL 0 = 0) (hILt : IL t ≤ M)
    (hIL : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ IL u ∧ deriv IL u = L u ∧ 0 ≤ L u)
    (hZ : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Z_X u ∧ DifferentiableAt ℝ Z_V u ∧ 0 ≤ Z_X u ∧ 0 ≤ Z_V u)
    (hZX : ∀ u ∈ Set.Icc 0 t, deriv Z_X u ≤ Z_V u / mMin)
    (hZV : ∀ u ∈ Set.Icc 0 t, deriv Z_V u ≤ C1 * (1 + L u) * Z_X u + (C1 / mMin) * Z_V u) :
    Z_X t + Z_V t ≤ (Z_X 0 + Z_V 0) * Real.exp ((1 / mMin + C1 / mMin + C1) * t + C1 * M) := by
  let Q : ℝ → ℝ := fun u => Z_X u + Z_V u
  let A : ℝ → ℝ := fun u => (1 / mMin + C1 / mMin + C1) * u + C1 * IL u
  have hQ_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Q u :=
    fun u hu => (hZ u hu).1.add (hZ u hu).2.1
  have hA_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ A u := fun u hu =>
    ((differentiableAt_id.const_mul _).add ((hIL u hu).1.const_mul C1))
  have hA_deriv : ∀ u ∈ Set.Icc 0 t, deriv A u = (1 / mMin + C1 / mMin + C1) + C1 * L u := by
    intro u hu
    have h1 : HasDerivAt (fun x => (1 / mMin + C1 / mMin + C1) * x) (1 / mMin + C1 / mMin + C1) u := by
      simpa using (hasDerivAt_id u).const_mul (1 / mMin + C1 / mMin + C1)
    have h2 : HasDerivAt (fun x => C1 * IL x) (C1 * L u) u := by
      have hd := (hIL u hu).1.hasDerivAt
      rw [(hIL u hu).2.1] at hd
      exact hd.const_mul C1
    exact (h1.add h2).deriv
  have hODE : ∀ u ∈ Set.Icc 0 t, deriv Q u ≤ deriv A u * Q u := by
    intro u hu
    have hdQ : deriv Q u = deriv Z_X u + deriv Z_V u :=
      ((hZ u hu).1.hasDerivAt.add (hZ u hu).2.1.hasDerivAt).deriv
    rw [hdQ, hA_deriv u hu]
    have hZXu := hZX u hu
    have hZVu := hZV u hu
    have hX0 := (hZ u hu).2.2.1
    have hV0 := (hZ u hu).2.2.2
    have hL0 := (hIL u hu).2.2
    have hm1 : 0 < 1 / mMin := div_pos zero_lt_one hmMin
    have hm2 : 0 < C1 / mMin := div_pos (by linarith) hmMin
    have hdivV : Z_V u / mMin = (1 / mMin) * Z_V u := by ring
    have hC1_0 : 0 ≤ C1 := by linarith
    have h1 : 0 ≤ (1 / mMin) * Z_X u := mul_nonneg (le_of_lt hm1) hX0
    have h2 : 0 ≤ (C1 / mMin) * Z_X u := mul_nonneg (le_of_lt hm2) hX0
    have h3 : 0 ≤ C1 * Z_V u := mul_nonneg hC1_0 hV0
    have h4 : 0 ≤ (C1 * L u) * Z_V u := mul_nonneg (mul_nonneg hC1_0 hL0) hV0
    dsimp only [Q]
    nlinarith
  have hGron := gronwall_ode_general ht Q A hQ_diff hA_diff hODE t ⟨ht, le_refl t⟩
  have hA0 : A 0 = 0 := by simp [A, hIL0]
  have hAt : A t ≤ (1 / mMin + C1 / mMin + C1) * t + C1 * M := by
    dsimp only [A]
    nlinarith
  have hQ0 : 0 ≤ Q 0 := add_nonneg (hZ 0 ⟨le_refl 0, ht⟩).2.2.1 (hZ 0 ⟨le_refl 0, ht⟩).2.2.2
  rw [hA0, sub_zero] at hGron
  exact le_trans hGron (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hAt) hQ0)

theorem lem62_intermediate_momenta (t P C1 M : ℝ) (L IL Z_X Z_V : ℝ → ℝ)
    (ht : 0 ≤ t) (hP : 1 ≤ P) (hC1 : 1 ≤ C1) (hM : 2 ≤ M)
    (hIL0 : IL 0 = 0) (hILt : IL t ≤ M)
    (hIL : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ IL u ∧ deriv IL u = L u ∧ 0 ≤ L u)
    (hZ : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Z_X u ∧ DifferentiableAt ℝ Z_V u ∧ 0 ≤ Z_X u ∧ 0 ≤ Z_V u)
    (hZX : ∀ u ∈ Set.Icc 0 t, deriv Z_X u ≤ (2 / P) * Z_V u)
    (hZV : ∀ u ∈ Set.Icc 0 t, deriv Z_V u ≤ C1 * (1 + L u) * Z_X u + (2 * C1 / P) * Z_V u) :
    let γ : ℝ := Real.sqrt (M / P)
    let C2 : ℝ := (2 + 3 * C1) * t + C1
    ∀ u ∈ Set.Icc 0 t,
      γ * Z_X u + P⁻¹ * Z_V u ≤ (γ * Z_X 0 + P⁻¹ * Z_V 0) * Real.exp (C2 * γ) := by
  intro γ C2 u hu
  have hPpos : 0 < P := by linarith
  have hMpos : 0 < M := by linarith
  have hγpos : 0 < γ := Real.sqrt_pos.2 (div_pos hMpos hPpos)
  have hγsq : γ ^ 2 = M / P := Real.sq_sqrt (le_of_lt (div_pos hMpos hPpos))
  have hPγ_eq : P * γ ^ 2 = M := by
    rw [hγsq, mul_div_cancel₀ _ (ne_of_gt hPpos)]
  let Q : ℝ → ℝ := fun s => γ * Z_X s + P⁻¹ * Z_V s
  let A : ℝ → ℝ := fun s => (2 * γ + C1 / (P * γ) + 2 * C1 / P) * s + (C1 / (P * γ)) * IL s
  have hQ_diff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ Q s :=
    fun s hs => ((hZ s hs).1.const_mul γ).add ((hZ s hs).2.1.const_mul P⁻¹)
  have hA_diff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ A s :=
    fun s hs => (differentiableAt_id.const_mul _).add ((hIL s hs).1.const_mul _)
  have hA_deriv : ∀ s ∈ Set.Icc 0 t,
      deriv A s = (2 * γ + C1 / (P * γ) + 2 * C1 / P) + (C1 / (P * γ)) * L s := by
    intro s hs
    have h1 : HasDerivAt (fun x => (2 * γ + C1 / (P * γ) + 2 * C1 / P) * x)
        (2 * γ + C1 / (P * γ) + 2 * C1 / P) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * γ + C1 / (P * γ) + 2 * C1 / P)
    have h2 : HasDerivAt (fun x => (C1 / (P * γ)) * IL x) ((C1 / (P * γ)) * L s) s := by
      have hd := (hIL s hs).1.hasDerivAt
      rw [(hIL s hs).2.1] at hd
      exact hd.const_mul (C1 / (P * γ))
    exact (h1.add h2).deriv
  have hODE : ∀ s ∈ Set.Icc 0 t, deriv Q s ≤ deriv A s * Q s := by
    intro s hs
    have hdQ : deriv Q s = γ * deriv Z_X s + P⁻¹ * deriv Z_V s :=
      (((hZ s hs).1.hasDerivAt.const_mul γ).add ((hZ s hs).2.1.hasDerivAt.const_mul P⁻¹)).deriv
    rw [hdQ, hA_deriv s hs]
    have hX0 := (hZ s hs).2.2.1
    have hV0 := (hZ s hs).2.2.2
    have hL0 := (hIL s hs).2.2
    have h1 : γ * deriv Z_X s ≤ (2 * γ) * (P⁻¹ * Z_V s) := by
      have := mul_le_mul_of_nonneg_left (hZX s hs) (le_of_lt hγpos)
      have heq : γ * ((2 / P) * Z_V s) = (2 * γ) * (P⁻¹ * Z_V s) := by
        rw [div_eq_mul_inv]; ring
      linarith
    have h2 : P⁻¹ * deriv Z_V s ≤
        (C1 / (P * γ) + (C1 / (P * γ)) * L s) * (γ * Z_X s) + (2 * C1 / P) * (P⁻¹ * Z_V s) := by
      have := mul_le_mul_of_nonneg_left (hZV s hs) (inv_nonneg.2 (le_of_lt hPpos))
      have heq : P⁻¹ * (C1 * (1 + L s) * Z_X s + (2 * C1 / P) * Z_V s) =
          (C1 / (P * γ) + (C1 / (P * γ)) * L s) * (γ * Z_X s) + (2 * C1 / P) * (P⁻¹ * Z_V s) := by
        field_simp [ne_of_gt hPpos, ne_of_gt hγpos]
      linarith
    have hnonneg_X : 0 ≤ γ * Z_X s := mul_nonneg (le_of_lt hγpos) hX0
    have hnonneg_V : 0 ≤ P⁻¹ * Z_V s := mul_nonneg (inv_nonneg.2 (le_of_lt hPpos)) hV0
    have hPγ_pos : 0 < P * γ := mul_pos hPpos hγpos
    have hc1 : 0 ≤ 2 * γ := by linarith
    have hc2 : 0 ≤ C1 / (P * γ) := div_nonneg (by linarith) (le_of_lt hPγ_pos)
    have hc3 : 0 ≤ 2 * C1 / P := div_nonneg (by linarith) (le_of_lt hPpos)
    have hc4 : 0 ≤ (C1 / (P * γ)) * L s := mul_nonneg hc2 hL0
    dsimp only [Q]
    nlinarith
  have hGron := gronwall_ode_general ht Q A hQ_diff hA_diff hODE u hu
  have hA0 : A 0 = 0 := by simp [A, hIL0]
  have hIL_mono : MonotoneOn IL (Set.Icc 0 t) :=
    monotone_of_deriv_nonneg_Icc ht IL (fun s hs => (hIL s hs).1)
      (fun s hs => by rw [(hIL s hs).2.1]; exact (hIL s hs).2.2)
  have hILu_le : IL u ≤ M := le_trans (hIL_mono hu ⟨ht, le_refl t⟩ hu.2) hILt
  have hinv_Pγ_le : 1 / (P * γ) ≤ γ := by
    have hPγ_pos : 0 < P * γ := mul_pos hPpos hγpos
    rw [div_le_iff₀ hPγ_pos]
    have : γ * (P * γ) = M := by nlinarith [hPγ_eq]
    linarith
  have hinv_P_le : 1 / P ≤ γ := by
    have h1 : (1 / P) ^ 2 ≤ γ ^ 2 := by
      rw [hγsq, div_pow, one_pow]
      rw [div_le_div_iff₀ (sq_pos_of_pos hPpos) hPpos]
      nlinarith
    nlinarith [div_nonneg zero_le_one (le_of_lt hPpos)]
  have hM_div_Pγ : M / (P * γ) = γ := by
    have hPγ_pos : 0 < P * γ := mul_pos hPpos hγpos
    rw [div_eq_iff (ne_of_gt hPγ_pos)]
    nlinarith [hPγ_eq]
  have hAu_le : A u ≤ C2 * γ := by
    dsimp only [A, C2]
    have hterm1 : C1 / (P * γ) ≤ C1 * γ := by
      have : C1 / (P * γ) = C1 * (1 / (P * γ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hinv_Pγ_le (by linarith)
    have hterm2 : 2 * C1 / P ≤ 2 * C1 * γ := by
      have : 2 * C1 / P = (2 * C1) * (1 / P) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hinv_P_le (by linarith)
    have hterm3 : (C1 / (P * γ)) * IL u ≤ C1 * γ := by
      have hPγ_pos : 0 < P * γ := mul_pos hPpos hγpos
      calc
        (C1 / (P * γ)) * IL u ≤ (C1 / (P * γ)) * M :=
          mul_le_mul_of_nonneg_left hILu_le (div_nonneg (by linarith) (le_of_lt hPγ_pos))
        _ = C1 * (M / (P * γ)) := by ring
        _ = C1 * γ := by rw [hM_div_Pγ]
    have hcoeff_le : 2 * γ + C1 / (P * γ) + 2 * C1 / P ≤ (2 + 3 * C1) * γ := by linarith
    have hcoeff_nonneg : 0 ≤ (2 + 3 * C1) * γ := by positivity
    have hmul_u : (2 * γ + C1 / (P * γ) + 2 * C1 / P) * u ≤ (2 + 3 * C1) * γ * t := by
      calc
        (2 * γ + C1 / (P * γ) + 2 * C1 / P) * u ≤ ((2 + 3 * C1) * γ) * u :=
          mul_le_mul_of_nonneg_right hcoeff_le hu.1
        _ ≤ ((2 + 3 * C1) * γ) * t :=
          mul_le_mul_of_nonneg_left hu.2 hcoeff_nonneg
    linarith
  have hQ0 : 0 ≤ Q 0 := add_nonneg
    (mul_nonneg (le_of_lt hγpos) (hZ 0 ⟨le_refl 0, ht⟩).2.2.1)
    (mul_nonneg (inv_nonneg.2 (le_of_lt hPpos)) (hZ 0 ⟨le_refl 0, ht⟩).2.2.2)
  rw [hA0, sub_zero] at hGron
  exact le_trans hGron (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hAu_le) hQ0)

theorem lem62_high_momenta (t P C1 M : ℝ) (L IL Z_X Z_V : ℝ → ℝ)
    (ht : 0 ≤ t) (hP : 1 ≤ P) (hC1 : 1 ≤ C1) (hM : 2 ≤ M) (hMP : M / 2 ≤ P)
    (hIL0 : IL 0 = 0) (hILt : IL t ≤ M)
    (hIL : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ IL u ∧ deriv IL u = L u ∧ 0 ≤ L u)
    (hZ : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Z_X u ∧ DifferentiableAt ℝ Z_V u ∧ 0 ≤ Z_X u ∧ 0 ≤ Z_V u)
    (hZX : ∀ u ∈ Set.Icc 0 t, deriv Z_X u ≤ (2 / P) * Z_V u)
    (hZV : ∀ u ∈ Set.Icc 0 t, deriv Z_V u ≤ C1 * (1 + L u) * Z_X u + (2 * C1 / P) * Z_V u) :
    let C2 : ℝ := (2 + 3 * C1) * t + C1
    let E0 : ℝ := Real.exp (Real.sqrt 2 * C2)
    (Z_X 0 = 1 → Z_V 0 = 0 →
      Z_X t ≤ E0 ∧ Z_V t ≤ (C1 * (t + M) * E0) * Real.exp (2 * C1 * t)) ∧
    (Z_X 0 = 0 → Z_V 0 = 1 →
      Z_V t ≤ E0 ∧ Z_X t ≤ (2 * t * E0) / P) := by
  intro C2 E0
  have hPpos : 0 < P := by linarith
  have hMpos : 0 < M := by linarith
  set γ : ℝ := Real.sqrt (M / P)
  have hγpos : 0 < γ := Real.sqrt_pos.2 (div_pos hMpos hPpos)
  have hγle : γ ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hPpos]
    linarith
  have hC2_nonneg : 0 ≤ C2 := by positivity
  have hExp_le : Real.exp (C2 * γ) ≤ E0 := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hγle hC2_nonneg
    linarith
  have hInter := lem62_intermediate_momenta t P C1 M L IL Z_X Z_V ht hP hC1 hM hIL0 hILt hIL hZ hZX hZV
  constructor
  · intro hX0 hV0
    have hZX_le : ∀ u ∈ Set.Icc 0 t, Z_X u ≤ E0 := by
      intro u hu
      have h1 := hInter u hu
      rw [hX0, hV0, mul_one, mul_zero, add_zero] at h1
      have hV_nonneg : 0 ≤ P⁻¹ * Z_V u := mul_nonneg (inv_nonneg.2 (le_of_lt hPpos)) (hZ u hu).2.2.2
      have h2 : γ * Z_X u ≤ γ * E0 :=
        le_trans (le_add_of_nonneg_right hV_nonneg)
          (le_trans h1 (mul_le_mul_of_nonneg_left hExp_le (le_of_lt hγpos)))
      exact le_of_mul_le_mul_left h2 hγpos
    refine ⟨hZX_le t ⟨ht, le_refl t⟩, ?_⟩
    -- Integrate Z_V' - 2 C1 Z_V ≤ C1 (1 + L) E0 via integrating factor exp(-2 C1 u)
    let H : ℝ → ℝ := fun u => Z_V u * Real.exp (-(2 * C1) * u) - C1 * E0 * (u + IL u)
    have hH_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ H u := fun u hu =>
      ((hZ u hu).2.1.mul ((differentiableAt_id.const_mul (-(2 * C1))).exp)).sub
        ((differentiableAt_id.add (hIL u hu).1).const_mul (C1 * E0))
    have hH_anti : AntitoneOn H (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun u hu => (hH_diff u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hH_diff u (interior_subset hu)).differentiableWithinAt) ?_
      intro u hu
      have hu' : u ∈ Set.Icc 0 t := interior_subset hu
      have h1 : HasDerivAt (fun x => Z_V x * Real.exp (-(2 * C1) * x))
          (deriv Z_V u * Real.exp (-(2 * C1) * u) +
            Z_V u * (Real.exp (-(2 * C1) * u) * (-(2 * C1)))) u := by
        have he : HasDerivAt (fun x => Real.exp (-(2 * C1) * x))
            (Real.exp (-(2 * C1) * u) * (-(2 * C1))) u := by
          simpa using ((hasDerivAt_id u).const_mul (-(2 * C1))).exp
        exact (hZ u hu').2.1.hasDerivAt.mul he
      have h2 : HasDerivAt (fun x => C1 * E0 * (x + IL x)) (C1 * E0 * (1 + L u)) u := by
        have hil := (hIL u hu').1.hasDerivAt
        rw [(hIL u hu').2.1] at hil
        exact ((hasDerivAt_id u).add hil).const_mul (C1 * E0)
      have hH_hd : HasDerivAt H
          ((deriv Z_V u * Real.exp (-(2 * C1) * u) +
              Z_V u * (Real.exp (-(2 * C1) * u) * (-(2 * C1)))) - C1 * E0 * (1 + L u)) u :=
        h1.sub h2
      rw [hH_hd.deriv]
      have hE0_pos : 0 < E0 := Real.exp_pos _
      have hZV_step : deriv Z_V u - 2 * C1 * Z_V u ≤ C1 * (1 + L u) * E0 := by
        have hZV_u := hZV u hu'
        have h2C1_le : 2 * C1 / P ≤ 2 * C1 := div_le_self (by linarith) hP
        have hV_nonneg := (hZ u hu').2.2.2
        have hL_nonneg := (hIL u hu').2.2
        have hX_le := hZX_le u hu'
        have hterm1 : C1 * (1 + L u) * Z_X u ≤ C1 * (1 + L u) * E0 :=
          mul_le_mul_of_nonneg_left hX_le (by positivity)
        have hterm2 : (2 * C1 / P) * Z_V u ≤ 2 * C1 * Z_V u :=
          mul_le_mul_of_nonneg_right h2C1_le hV_nonneg
        linarith
      have hexp_le1 : Real.exp (-(2 * C1) * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [hu'.1]
      have hexp_pos : 0 < Real.exp (-(2 * C1) * u) := Real.exp_pos _
      have hfac :
          deriv Z_V u * Real.exp (-(2 * C1) * u) + Z_V u * (Real.exp (-(2 * C1) * u) * (-(2 * C1))) =
            (deriv Z_V u - 2 * C1 * Z_V u) * Real.exp (-(2 * C1) * u) := by ring
      rw [hfac]
      have hL_nonneg := (hIL u hu').2.2
      have hprod1 : (deriv Z_V u - 2 * C1 * Z_V u) * Real.exp (-(2 * C1) * u) ≤
          (C1 * (1 + L u) * E0) * Real.exp (-(2 * C1) * u) :=
        mul_le_mul_of_nonneg_right hZV_step (le_of_lt hexp_pos)
      have hprod2 : (C1 * (1 + L u) * E0) * Real.exp (-(2 * C1) * u) ≤ C1 * (1 + L u) * E0 :=
        mul_le_of_le_one_right (by positivity) hexp_le1
      linarith
    have hHt : H t ≤ H 0 := hH_anti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    have hH0 : H 0 = 0 := by simp [H, hV0, hIL0]
    rw [hH0] at hHt
    have hZV_mul : Z_V t * Real.exp (-(2 * C1) * t) ≤ C1 * (t + M) * E0 := by
      dsimp only [H] at hHt
      have hE0_pos : 0 < E0 := Real.exp_pos _
      have : C1 * E0 * (t + IL t) ≤ C1 * E0 * (t + M) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hZV_mul (le_of_lt (Real.exp_pos (2 * C1 * t)))
    have hlhs : Z_V t * Real.exp (-(2 * C1) * t) * Real.exp (2 * C1 * t) = Z_V t := by
      rw [mul_assoc, ← Real.exp_add]
      have : -(2 * C1) * t + 2 * C1 * t = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  · intro hX0 hV0
    have hZV_le : ∀ u ∈ Set.Icc 0 t, Z_V u ≤ E0 := by
      intro u hu
      have h1 := hInter u hu
      rw [hX0, hV0, mul_zero, zero_add, mul_one] at h1
      have hX_nonneg : 0 ≤ γ * Z_X u := mul_nonneg (le_of_lt hγpos) (hZ u hu).2.2.1
      have h2 : P⁻¹ * Z_V u ≤ P⁻¹ * E0 :=
        le_trans (le_add_of_nonneg_left hX_nonneg)
          (le_trans h1 (mul_le_mul_of_nonneg_left hExp_le (inv_nonneg.2 (le_of_lt hPpos))))
      exact le_of_mul_le_mul_left h2 (inv_pos.2 hPpos)
    refine ⟨hZV_le t ⟨ht, le_refl t⟩, ?_⟩
    let G : ℝ → ℝ := fun u => Z_X u - ((2 * E0) / P) * u
    have hG_diff : ∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ G u := fun u hu =>
      (hZ u hu).1.sub (differentiableAt_id.const_mul _)
    have hG_anti : AntitoneOn G (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun u hu => (hG_diff u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hG_diff u (interior_subset hu)).differentiableWithinAt) ?_
      intro u hu
      have hu' : u ∈ Set.Icc 0 t := interior_subset hu
      have hhd : HasDerivAt G (deriv Z_X u - (2 * E0) / P) u :=
        (hZ u hu').1.hasDerivAt.sub (by simpa using (hasDerivAt_id u).const_mul ((2 * E0) / P))
      rw [hhd.deriv]
      have hstep : (2 / P) * Z_V u ≤ (2 * E0) / P := by
        have := mul_le_mul_of_nonneg_left (hZV_le u hu') (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hPpos))
        linarith [show (2 / P) * E0 = (2 * E0) / P by ring]
      linarith [hZX u hu']
    have hGt : G t ≤ G 0 := hG_anti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    have hG0 : G 0 = 0 := by simp [G, hX0]
    rw [hG0] at hGt
    dsimp only [G] at hGt
    have : (2 * E0) / P * t = (2 * t * E0) / P := by ring
    linarith

/-! ### Top-Level Target 6 Theorem -/

/-- **Lemma 6.2 (`JacobianDamping`, Momentum-Scale Characteristic Jacobian Damping — Unconditional).** -/
theorem target6_lem62_characteristic_jacobian_damping :
    (∀ (m : ℝ), 0 < m → ∀ (v w : Vec3),
      norm3 (velDerivApply m v w) ≤ norm3 w / qRel m v) ∧
    (∀ (m mMax D : ℝ) (v V : Vec3),
      0 < m → m ≤ mMax → 0 ≤ D →
      4 * (mMax + 1 + D) ≤ qRel m v →
      norm3 (V - v) ≤ 2 * D →
      qRel m v / 2 ≤ qRel m V) ∧
    (∀ (t mMin C1 M : ℝ) (L IL Z_X Z_V : ℝ → ℝ),
      0 ≤ t → 0 < mMin → 1 ≤ C1 → 2 ≤ M →
      IL 0 = 0 → IL t ≤ M →
      (∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ IL u ∧ deriv IL u = L u ∧ 0 ≤ L u) →
      (∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Z_X u ∧ DifferentiableAt ℝ Z_V u ∧ 0 ≤ Z_X u ∧ 0 ≤ Z_V u) →
      (∀ u ∈ Set.Icc 0 t, deriv Z_X u ≤ Z_V u / mMin) →
      (∀ u ∈ Set.Icc 0 t, deriv Z_V u ≤ C1 * (1 + L u) * Z_X u + (C1 / mMin) * Z_V u) →
      Z_X t + Z_V t ≤ (Z_X 0 + Z_V 0) * Real.exp ((1 / mMin + C1 / mMin + C1) * t + C1 * M)) ∧
    (∀ (t P C1 M : ℝ) (L IL Z_X Z_V : ℝ → ℝ),
      0 ≤ t → 1 ≤ P → 1 ≤ C1 → 2 ≤ M →
      IL 0 = 0 → IL t ≤ M →
      (∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ IL u ∧ deriv IL u = L u ∧ 0 ≤ L u) →
      (∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Z_X u ∧ DifferentiableAt ℝ Z_V u ∧ 0 ≤ Z_X u ∧ 0 ≤ Z_V u) →
      (∀ u ∈ Set.Icc 0 t, deriv Z_X u ≤ (2 / P) * Z_V u) →
      (∀ u ∈ Set.Icc 0 t, deriv Z_V u ≤ C1 * (1 + L u) * Z_X u + (2 * C1 / P) * Z_V u) →
      let γ : ℝ := Real.sqrt (M / P)
      let C2 : ℝ := (2 + 3 * C1) * t + C1
      ∀ u ∈ Set.Icc 0 t,
        γ * Z_X u + P⁻¹ * Z_V u ≤ (γ * Z_X 0 + P⁻¹ * Z_V 0) * Real.exp (C2 * γ)) ∧
    (∀ (t P C1 M : ℝ) (L IL Z_X Z_V : ℝ → ℝ),
      0 ≤ t → 1 ≤ P → 1 ≤ C1 → 2 ≤ M → M / 2 ≤ P →
      IL 0 = 0 → IL t ≤ M →
      (∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ IL u ∧ deriv IL u = L u ∧ 0 ≤ L u) →
      (∀ u ∈ Set.Icc 0 t, DifferentiableAt ℝ Z_X u ∧ DifferentiableAt ℝ Z_V u ∧ 0 ≤ Z_X u ∧ 0 ≤ Z_V u) →
      (∀ u ∈ Set.Icc 0 t, deriv Z_X u ≤ (2 / P) * Z_V u) →
      (∀ u ∈ Set.Icc 0 t, deriv Z_V u ≤ C1 * (1 + L u) * Z_X u + (2 * C1 / P) * Z_V u) →
      let C2 : ℝ := (2 + 3 * C1) * t + C1
      let E0 : ℝ := Real.exp (Real.sqrt 2 * C2)
      (Z_X 0 = 1 → Z_V 0 = 0 →
        Z_X t ≤ E0 ∧ Z_V t ≤ (C1 * (t + M) * E0) * Real.exp (2 * C1 * t)) ∧
      (Z_X 0 = 0 → Z_V 0 = 1 →
        Z_V t ≤ E0 ∧ Z_X t ≤ (2 * t * E0) / P)) := by
  refine ⟨fun _ hm => velDerivApply_norm_le hm, ?_, lem62_low_momenta, lem62_intermediate_momenta,
    lem62_high_momenta⟩
  intro m mMax D v V hm hmMax hD hqv hdisp
  exact high_momentum_floor_twoD hm hmMax hD v V hqv hdisp

end

end

end RVMUnbounded
