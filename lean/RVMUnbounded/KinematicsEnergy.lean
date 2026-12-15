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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Target 1: Relativistic Kinematics, Poynting Flux, Energy Grönwall, and Initial-Cone Integral

Unconditional proofs of selected kinematic, 3D algebraic, scalar ODE, and 1D integral
estimates used in Section 1.1 (Eq. (2.3)), Lemma 2.3, Mass Normalization (Eq. (2.15)),
and Lemma 2.6 (Eqs. (2.21)–(2.22)).
-/

@[expose] public section

noncomputable section

namespace RVMUnbounded

/-! ### Elementary 3D Euclidean Algebra Helpers -/

theorem dot3_comm (x y : Vec3) : dot3 x y = dot3 y x := by
  unfold dot3; ring

theorem normSq3_nonneg (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem norm3_nonneg (x : Vec3) : 0 ≤ norm3 x :=
  Real.sqrt_nonneg _

theorem norm3_sq (x : Vec3) : (norm3 x) ^ 2 = normSq3 x :=
  Real.sq_sqrt (normSq3_nonneg x)

theorem lagrange_identity (x y : Vec3) :
    normSq3 x * normSq3 y - (dot3 x y) ^ 2 = normSq3 (cross3 x y) := by
  unfold normSq3 dot3 cross3
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

theorem abs_dot3_le_mul_norm3 (x y : Vec3) : |dot3 x y| ≤ norm3 x * norm3 y := by
  have hsq : (dot3 x y) ^ 2 ≤ (norm3 x * norm3 y) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq]
    have h := lagrange_identity x y
    have hnn := normSq3_nonneg (cross3 x y)
    linarith
  have hprod : 0 ≤ norm3 x * norm3 y := mul_nonneg (norm3_nonneg x) (norm3_nonneg y)
  nlinarith [sq_abs (dot3 x y), abs_nonneg (dot3 x y)]

theorem dot3_le_mul_norm3 (x y : Vec3) : dot3 x y ≤ norm3 x * norm3 y :=
  le_trans (le_abs_self _) (abs_dot3_le_mul_norm3 x y)

theorem norm3_smul (c : ℝ) (x : Vec3) : norm3 (c • x) = |c| * norm3 x := by
  unfold norm3 normSq3 dot3
  have h : (c * x 0) * (c * x 0) + (c * x 1) * (c * x 1) + (c * x 2) * (c * x 2) =
      c ^ 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) := by ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem norm3_add_le (x y : Vec3) : norm3 (x + y) ≤ norm3 x + norm3 y := by
  have hnn : 0 ≤ norm3 x + norm3 y := add_nonneg (norm3_nonneg x) (norm3_nonneg y)
  have hsq : (norm3 (x + y)) ^ 2 ≤ (norm3 x + norm3 y) ^ 2 := by
    rw [norm3_sq, add_sq, norm3_sq, norm3_sq]
    have hexp : normSq3 (x + y) = normSq3 x + 2 * dot3 x y + normSq3 y := by
      unfold normSq3 dot3; simp [Pi.add_apply]; ring
    rw [hexp]
    linarith [dot3_le_mul_norm3 x y]
  nlinarith [norm3_nonneg (x + y)]

theorem norm3_sub_le (x y : Vec3) : norm3 (x - y) ≤ norm3 x + norm3 y := by
  have h : x - y = x + (-1 : ℝ) • y := by
    ext i; simp [sub_eq_add_neg]
  rw [h]
  calc norm3 (x + (-1 : ℝ) • y) ≤ norm3 x + norm3 ((-1 : ℝ) • y) := norm3_add_le _ _
    _ = norm3 x + |(-1 : ℝ)| * norm3 y := by rw [norm3_smul]
    _ = norm3 x + norm3 y := by simp

theorem norm3_sub_comm (x y : Vec3) : norm3 (x - y) = norm3 (y - x) := by
  unfold norm3 normSq3 dot3
  congr 1; simp [Pi.sub_apply]; ring

/-! ### Relativistic Kinematics and Mass Normalization -/

theorem qRel_pos {m : ℝ} (hm : 0 < m) (v : Vec3) : 0 < qRel m v := by
  unfold qRel
  exact Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hm, normSq3_nonneg v])

theorem qRel_sq {m : ℝ} (_hm : 0 < m) (v : Vec3) : (qRel m v) ^ 2 = m ^ 2 + normSq3 v := by
  unfold qRel
  exact Real.sq_sqrt (by linarith [sq_nonneg m, normSq3_nonneg v])

theorem qRel_ge_mass {m : ℝ} (hm : 0 < m) (v : Vec3) : m ≤ qRel m v := by
  have h1 : m ^ 2 ≤ (qRel m v) ^ 2 := by
    rw [qRel_sq hm v]; linarith [normSq3_nonneg v]
  nlinarith [qRel_pos hm v]

theorem one_sub_normSq3_uRel {m : ℝ} (hm : 0 < m) (v : Vec3) :
    1 - normSq3 (uRel m v) = m ^ 2 / (qRel m v) ^ 2 := by
  have hq : qRel m v ≠ 0 := ne_of_gt (qRel_pos hm v)
  have hq2 : (qRel m v) ^ 2 = m ^ 2 + normSq3 v := qRel_sq hm v
  have hu : normSq3 (uRel m v) = normSq3 v / (qRel m v) ^ 2 := by
    unfold uRel normSq3 dot3
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hq]
  rw [hu]
  field_simp [hq]
  linarith [hq2]

theorem norm3_uRel_lt_one {m : ℝ} (hm : 0 < m) (v : Vec3) : norm3 (uRel m v) < 1 := by
  have h1 := one_sub_normSq3_uRel hm v
  have hpos : 0 < m ^ 2 / (qRel m v) ^ 2 := div_pos (sq_pos_of_pos hm) (sq_pos_of_pos (qRel_pos hm v))
  have hlt : normSq3 (uRel m v) < 1 := by linarith
  have hsq : (norm3 (uRel m v)) ^ 2 < 1 ^ 2 := by rw [norm3_sq]; linarith
  nlinarith [norm3_nonneg (uRel m v)]

theorem two_mul_deficit_eq {m : ℝ} (hm : 0 < m) {n : Vec3} (hn : IsUnitVec3 n) (v : Vec3) :
    2 * deficit m n v = normSq3 (n - uRel m v) + m ^ 2 / (qRel m v) ^ 2 := by
  have hexp : normSq3 (n - uRel m v) = normSq3 n - 2 * dot3 n (uRel m v) + normSq3 (uRel m v) := by
    unfold normSq3 dot3; simp [Pi.sub_apply]; ring
  rw [hexp, hn, ← one_sub_normSq3_uRel hm v]
  unfold deficit
  ring

theorem deficit_ge_lower {m : ℝ} (hm : 0 < m) {n : Vec3} (hn : IsUnitVec3 n) (v : Vec3) :
    m ^ 2 / (2 * (qRel m v) ^ 2) ≤ deficit m n v := by
  have h := two_mul_deficit_eq hm hn v
  have hnn := normSq3_nonneg (n - uRel m v)
  have hq : 0 < (qRel m v) ^ 2 := sq_pos_of_pos (qRel_pos hm v)
  have hdiv : m ^ 2 / (2 * (qRel m v) ^ 2) = (m ^ 2 / (qRel m v) ^ 2) / 2 := by ring
  rw [hdiv]
  linarith

theorem mass_norm_invariance {m : ℝ} (hm : 0 < m) (vhat : Vec3) :
    qRel m (m • vhat) = m * qRel 1 vhat ∧ uRel m (m • vhat) = uRel 1 vhat := by
  have hq : qRel m (m • vhat) = m * qRel 1 vhat := by
    unfold qRel normSq3 dot3
    simp only [Pi.smul_apply, smul_eq_mul, one_pow]
    have h : m ^ 2 + (m * vhat 0 * (m * vhat 0) + m * vhat 1 * (m * vhat 1) +
        m * vhat 2 * (m * vhat 2)) =
        m ^ 2 * (1 + (vhat 0 * vhat 0 + vhat 1 * vhat 1 + vhat 2 * vhat 2)) := by ring
    rw [h, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq (le_of_lt hm)]
  refine ⟨hq, ?_⟩
  unfold uRel
  rw [hq]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hq1 : qRel 1 vhat ≠ 0 := ne_of_gt (qRel_pos one_pos vhat)
  field_simp [hm0, hq1]

/-! ### 3D Poynting Flux and Backward Light-Cone Algebra -/

theorem poynting_light_cone_algebra {n : Vec3} (hn : IsUnitVec3 n) (E B : Vec3) :
    (normSq3 E + normSq3 B) - 2 * dot3 n (cross3 E B) =
      normSq3 (E + cross3 n B) + (dot3 n B) ^ 2 ∧
    norm3 (cross3 E B) ≤ (normSq3 E + normSq3 B) / 2 ∧
    (poyntingG n E B) ^ 2 ≤ 2 * (normSq3 (E + cross3 n B) + (dot3 n B) ^ 2) := by
  have hid : (normSq3 E + normSq3 B) - 2 * dot3 n (cross3 E B) =
      normSq3 (E + cross3 n B) + (dot3 n B) ^ 2 := by
    have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := hn
    unfold normSq3 dot3 cross3
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    nlinarith [hn']
  have hcross : norm3 (cross3 E B) ≤ (normSq3 E + normSq3 B) / 2 := by
    have hsq : normSq3 (cross3 E B) ≤ ((normSq3 E + normSq3 B) / 2) ^ 2 := by
      have hlag := lagrange_identity E B
      have hnn : 0 ≤ (dot3 E B) ^ 2 := sq_nonneg _
      have ham : normSq3 E * normSq3 B ≤ ((normSq3 E + normSq3 B) / 2) ^ 2 := by
        nlinarith [sq_nonneg (normSq3 E - normSq3 B)]
      linarith
    have hnn : 0 ≤ (normSq3 E + normSq3 B) / 2 := by
      linarith [normSq3_nonneg E, normSq3_nonneg B]
    have hnsq : (norm3 (cross3 E B)) ^ 2 ≤ ((normSq3 E + normSq3 B) / 2) ^ 2 := by
      rw [norm3_sq]; exact hsq
    nlinarith [norm3_nonneg (cross3 E B)]
  have hG : (poyntingG n E B) ^ 2 ≤ 2 * (normSq3 (E + cross3 n B) + (dot3 n B) ^ 2) := by
    unfold poyntingG
    have h1 := norm3_sq (E + cross3 n B)
    have h2 : |dot3 n B| ^ 2 = (dot3 n B) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (norm3 (E + cross3 n B) - |dot3 n B|)]
  exact ⟨hid, hcross, hG⟩

/-! ### Multispecies Energy Grönwall ODE and Conservation -/

theorem energy_gronwall_ode {T Λ E0 : ℝ} (hT : 0 ≤ T) (_hΛ : 0 ≤ Λ) (E : ℝ → ℝ)
    (hE0 : E 0 = E0)
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ E t)
    (hode : ∀ t ∈ Set.Icc 0 T, deriv E t ≤ Λ * E t) :
    ∀ t ∈ Set.Icc 0 T, E t ≤ E0 * Real.exp (Λ * t) := by
  intro t ht
  let g : ℝ → ℝ := fun s => E s * Real.exp (-Λ * s)
  have hg_hasDeriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt g ((deriv E s - Λ * E s) * Real.exp (-Λ * s)) s := by
    intro s hs
    have h1 : HasDerivAt E (deriv E s) s := (hdiff s hs).hasDerivAt
    have h2 : HasDerivAt (fun u => -Λ * u) (-Λ) s := by
      simpa using (hasDerivAt_id s).const_mul (-Λ)
    have h3 : HasDerivAt (fun u => Real.exp (-Λ * u)) (Real.exp (-Λ * s) * (-Λ)) s :=
      h2.exp
    have hmul := h1.mul h3
    convert hmul using 1
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun s hs =>
    (hg_hasDeriv s hs).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 T)) := fun s hs =>
    (hg_hasDeriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hg_deriv_nonpos : ∀ s ∈ interior (Set.Icc 0 T), deriv g s ≤ 0 := by
    intro s hs
    have hs' := interior_subset hs
    rw [(hg_hasDeriv s hs').deriv]
    have h1 : deriv E s - Λ * E s ≤ 0 := by linarith [hode s hs']
    exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt (Real.exp_pos _))
  have hanti : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont hg_diff hg_deriv_nonpos
  have hle : g t ≤ g 0 := hanti ⟨le_refl 0, hT⟩ ht ht.1
  have hg0 : g 0 = E0 := by simp [g, hE0]
  rw [hg0] at hle
  have hpos : 0 < Real.exp (Λ * t) := Real.exp_pos _
  have hmul : g t * Real.exp (Λ * t) ≤ E0 * Real.exp (Λ * t) :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
  have hcancel : g t * Real.exp (Λ * t) = E t := by
    dsimp [g]
    rw [mul_assoc, ← Real.exp_add]
    have h0 : -Λ * t + Λ * t = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  linarith

theorem energy_conservation_zero_deriv {T E0 : ℝ} (hT : 0 ≤ T) (E : ℝ → ℝ)
    (hE0 : E 0 = E0)
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ E t)
    (hode : ∀ t ∈ Set.Icc 0 T, deriv E t = 0) :
    ∀ t ∈ Set.Icc 0 T, E t = E0 := by
  intro t ht
  have hle : E t ≤ E0 := by
    have h := energy_gronwall_ode hT (le_refl 0) E hE0 hdiff
      (fun s hs => by rw [hode s hs]; simp) t ht
    simpa using h
  have hge : -E t ≤ -E0 := by
    have h := @energy_gronwall_ode T 0 (-E0) hT (le_refl 0) (fun s => -E s)
      (by simp [hE0])
      (fun s hs => (hdiff s hs).neg)
      (fun s hs => by
        have hd : deriv (fun u => -E u) s = -deriv E s := ((hdiff s hs).hasDerivAt.neg).deriv
        rw [hd, hode s hs]
        simp) t ht
    simpa using h
  linarith

/-! ### Initial-Cone Kernel Bound and Universal Polar Integral (Lemma 2.6) -/

theorem initial_cone_kernel_bound {n0 : Vec3} (hn0 : IsUnitVec3 n0) (v0 a : Vec3)
    (ha : normSq3 a < 1) :
    let u0 := uRel 1 v0
    let d0 := deficit 1 n0 v0
    let D := 1 - dot3 n0 a
    let e := 1 - dot3 a u0
    let k0 := u0 - (e / D) • n0
    D • k0 = D • (u0 - n0) + (dot3 a (u0 - n0)) • n0 ∧
    norm3 (D • k0) / d0 ≤ 3 * Real.sqrt 2 / Real.sqrt d0 := by
  intro u0 d0 D e k0
  have hn0_norm : norm3 n0 = 1 := by
    unfold norm3; rw [hn0, Real.sqrt_one]
  have ha_norm : norm3 a < 1 := by
    have hsq : (norm3 a) ^ 2 < 1 ^ 2 := by rw [norm3_sq]; linarith
    nlinarith [norm3_nonneg a]
  have hD_pos : 0 < D := by
    have hdot : dot3 n0 a ≤ norm3 n0 * norm3 a := dot3_le_mul_norm3 n0 a
    rw [hn0_norm, one_mul] at hdot
    dsimp [D]; linarith
  have hD_le : D ≤ 2 := by
    have hdot : -1 ≤ dot3 n0 a := by
      have habs := abs_dot3_le_mul_norm3 n0 a
      rw [hn0_norm, one_mul] at habs
      linarith [(abs_le.mp habs).1]
    dsimp [D]; linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hid : D • k0 = D • (u0 - n0) + (dot3 a (u0 - n0)) • n0 := by
    ext i
    change D * (u0 i - (e / D) * n0 i) = D * (u0 i - n0 i) + dot3 a (u0 - n0) * n0 i
    have hdot_sub : dot3 a (u0 - n0) = dot3 a u0 - dot3 a n0 := by
      unfold dot3
      change a 0 * (u0 0 - n0 0) + a 1 * (u0 1 - n0 1) + a 2 * (u0 2 - n0 2) = _
      ring
    rw [hdot_sub, dot3_comm a n0]
    dsimp [e, D] at hD_ne ⊢
    field_simp [hD_ne]
    ring
  refine ⟨hid, ?_⟩
  have hd0_pos : 0 < d0 := by
    have hlow := deficit_ge_lower one_pos hn0 v0
    have hpos : 0 < (1 : ℝ) ^ 2 / (2 * (qRel 1 v0) ^ 2) :=
      div_pos (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (qRel_pos one_pos v0)))
    exact lt_of_lt_of_le hpos hlow
  have hdiff_le : norm3 (u0 - n0) ≤ Real.sqrt (2 * d0) := by
    have h2d := two_mul_deficit_eq one_pos hn0 v0
    have hpos_m : 0 ≤ (1 : ℝ) ^ 2 / (qRel 1 v0) ^ 2 := by positivity
    have hsq : normSq3 (u0 - n0) ≤ 2 * d0 := by
      have hcomm : normSq3 (u0 - n0) = normSq3 (n0 - u0) := by
        rw [← norm3_sq, ← norm3_sq, norm3_sub_comm]
      rw [hcomm]
      dsimp [d0, u0] at h2d ⊢
      linarith
    have hnsq : (norm3 (u0 - n0)) ^ 2 ≤ (Real.sqrt (2 * d0)) ^ 2 := by
      rw [norm3_sq, Real.sq_sqrt (by linarith)]
      exact hsq
    nlinarith [norm3_nonneg (u0 - n0), Real.sqrt_nonneg (2 * d0)]
  have hnorm_Dk0 : norm3 (D • k0) ≤ 3 * norm3 (u0 - n0) := by
    rw [hid]
    calc norm3 (D • (u0 - n0) + (dot3 a (u0 - n0)) • n0)
        ≤ norm3 (D • (u0 - n0)) + norm3 ((dot3 a (u0 - n0)) • n0) := norm3_add_le _ _
      _ = |D| * norm3 (u0 - n0) + |dot3 a (u0 - n0)| * norm3 n0 := by
          rw [norm3_smul, norm3_smul]
      _ ≤ 2 * norm3 (u0 - n0) + (norm3 a * norm3 (u0 - n0)) * 1 := by
          rw [abs_of_pos hD_pos, hn0_norm]
          have h1 : D * norm3 (u0 - n0) ≤ 2 * norm3 (u0 - n0) :=
            mul_le_mul_of_nonneg_right hD_le (norm3_nonneg _)
          have h2 : |dot3 a (u0 - n0)| * 1 ≤ norm3 a * norm3 (u0 - n0) * 1 := by
            simpa using abs_dot3_le_mul_norm3 a (u0 - n0)
          linarith
      _ ≤ 3 * norm3 (u0 - n0) := by
          nlinarith [norm3_nonneg (u0 - n0)]
  have hsqrt_prod : Real.sqrt (2 * d0) = Real.sqrt 2 * Real.sqrt d0 :=
    Real.sqrt_mul (by norm_num) d0
  have hsqrt_pos : 0 < Real.sqrt d0 := Real.sqrt_pos.mpr hd0_pos
  have hbound : norm3 (D • k0) ≤ 3 * Real.sqrt 2 * Real.sqrt d0 := by
    calc norm3 (D • k0) ≤ 3 * norm3 (u0 - n0) := hnorm_Dk0
      _ ≤ 3 * Real.sqrt (2 * d0) := by linarith
      _ = 3 * Real.sqrt 2 * Real.sqrt d0 := by rw [hsqrt_prod]; ring
  rw [div_le_div_iff₀ hd0_pos hsqrt_pos]
  calc norm3 (D • k0) * Real.sqrt d0
      ≤ (3 * Real.sqrt 2 * Real.sqrt d0) * Real.sqrt d0 :=
        mul_le_mul_of_nonneg_right hbound (le_of_lt hsqrt_pos)
    _ = 3 * Real.sqrt 2 * (Real.sqrt d0 * Real.sqrt d0) := by ring
    _ = 3 * Real.sqrt 2 * d0 := by rw [Real.mul_self_sqrt (le_of_lt hd0_pos)]

theorem universal_polar_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ s in (-1 : ℝ)..1, (1 - r * s) ^ (-(1 : ℝ) / 2)) =
      4 / (Real.sqrt (1 + r) + Real.sqrt (1 - r)) ∧
    (∫ s in (-1 : ℝ)..1, (1 - r * s) ^ (-(1 : ℝ) / 2)) ≤ 4 := by
  have hsum_ge_one : 1 ≤ Real.sqrt (1 + r) + Real.sqrt (1 - r) := by
    have h1 : 1 ≤ Real.sqrt (1 + r) := Real.one_le_sqrt.mpr (by linarith)
    linarith [Real.sqrt_nonneg (1 - r)]
  have hle_four : 4 / (Real.sqrt (1 + r) + Real.sqrt (1 - r)) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hint : (∫ s in (-1 : ℝ)..1, (1 - 0 * s) ^ (-(1 : ℝ) / 2)) = 2 := by
      simp
      norm_num
    have hrhs : (4 : ℝ) / (Real.sqrt (1 + 0) + Real.sqrt (1 - 0)) = 2 := by
      norm_num
    rw [hint, hrhs]
    exact ⟨rfl, by norm_num⟩
  · let F : ℝ → ℝ := fun s => -(2 / r) * Real.sqrt (1 - r * s)
    have hpos_on : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, 0 < 1 - r * s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      nlinarith [hs.1, hs.2]
    have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - r * s) ^ (-(1 : ℝ) / 2)) s := by
      intro s hs
      have hps : 0 < 1 - r * s := hpos_on s hs
      have hinner : HasDerivAt (fun u : ℝ => 1 - r * u) (-r) s := by
        have h1 : HasDerivAt (fun u : ℝ => (-r) * u) (-r) s := by
          simpa using (hasDerivAt_id s).const_mul (-r)
        have h2 : HasDerivAt (fun u : ℝ => 1 + (-r) * u) (-r) s := h1.const_add 1
        convert h2 using 1
        ext u; ring
      have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 - r * u))
          ((2 * Real.sqrt (1 - r * s))⁻¹ * (-r)) s := by
        have hc := HasDerivAt.sqrt hinner (ne_of_gt hps)
        convert hc using 1
        ring
      have hF : HasDerivAt F (-(2 / r) * ((2 * Real.sqrt (1 - r * s))⁻¹ * (-r))) s :=
        hsqrt.const_mul (-(2 / r))
      convert hF using 1
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      have hsne : Real.sqrt (1 - r * s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hps)
      have hpow : (1 - r * s) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - r * s))⁻¹ := by
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hps),
            ← Real.sqrt_eq_rpow]
      rw [hpow]
      field_simp [hrne, hsne]
    have hcont : ContinuousOn (fun s => (1 - r * s) ^ (-(1 : ℝ) / 2)) (Set.uIcc (-1 : ℝ) 1) := by
      intro s hs
      have hps : 0 < 1 - r * s := hpos_on s hs
      have hc1 : ContinuousAt (fun u => 1 - r * u) s :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      exact (ContinuousAt.rpow_const hc1 (Or.inl (ne_of_gt hps))).continuousWithinAt
    have hint : (∫ s in (-1 : ℝ)..1, (1 - r * s) ^ (-(1 : ℝ) / 2)) = F 1 - F (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hval : F 1 - F (-1) = 4 / (Real.sqrt (1 + r) + Real.sqrt (1 - r)) := by
      dsimp [F]
      have hsum_ne : Real.sqrt (1 + r) + Real.sqrt (1 - r) ≠ 0 := by linarith
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      have hdiff_sq : (Real.sqrt (1 + r) - Real.sqrt (1 - r)) *
          (Real.sqrt (1 + r) + Real.sqrt (1 - r)) = 2 * r := by
        have h1 : (Real.sqrt (1 + r)) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
        have h2 : (Real.sqrt (1 - r)) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
        nlinarith
      have hrew : (1 - r * (-1 : ℝ)) = 1 + r := by ring
      rw [mul_one, hrew]
      field_simp [hrne, hsum_ne]
      linarith
    rw [hint, hval]
    exact ⟨rfl, hle_four⟩

/-! ### Target 1 Assembly -/

public theorem target1_kinematics_poynting_and_energy :
    (∀ (m : ℝ), 0 < m → ∀ (v : Vec3),
      1 - normSq3 (uRel m v) = m ^ 2 / (qRel m v) ^ 2 ∧
      norm3 (uRel m v) < 1 ∧
      m ≤ qRel m v) ∧
    (∀ (m : ℝ), 0 < m → ∀ (n v : Vec3), IsUnitVec3 n →
      2 * deficit m n v = normSq3 (n - uRel m v) + m ^ 2 / (qRel m v) ^ 2 ∧
      m ^ 2 / (2 * (qRel m v) ^ 2) ≤ deficit m n v) ∧
    (∀ (m : ℝ), 0 < m → ∀ (vhat : Vec3),
      qRel m (m • vhat) = m * qRel 1 vhat ∧
      uRel m (m • vhat) = uRel 1 vhat) ∧
    (∀ (n E B : Vec3), IsUnitVec3 n →
      (normSq3 E + normSq3 B) - 2 * dot3 n (cross3 E B) =
        normSq3 (E + cross3 n B) + (dot3 n B) ^ 2 ∧
      norm3 (cross3 E B) ≤ (normSq3 E + normSq3 B) / 2 ∧
      (poyntingG n E B) ^ 2 ≤ 2 * (normSq3 (E + cross3 n B) + (dot3 n B) ^ 2)) ∧
    (∀ (T Λ E0 : ℝ), 0 ≤ T → 0 ≤ Λ → ∀ (E : ℝ → ℝ),
      E 0 = E0 →
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ E t) →
      (∀ t ∈ Set.Icc 0 T, deriv E t ≤ Λ * E t) →
      ∀ t ∈ Set.Icc 0 T, E t ≤ E0 * Real.exp (Λ * t)) ∧
    (∀ (T E0 : ℝ), 0 ≤ T → ∀ (E : ℝ → ℝ),
      E 0 = E0 →
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ E t) →
      (∀ t ∈ Set.Icc 0 T, deriv E t = 0) →
      ∀ t ∈ Set.Icc 0 T, E t = E0) ∧
    (∀ (n0 v0 a : Vec3), IsUnitVec3 n0 → normSq3 a < 1 →
      let u0 := uRel 1 v0
      let d0 := deficit 1 n0 v0
      let D := 1 - dot3 n0 a
      let e := 1 - dot3 a u0
      let k0 := u0 - (e / D) • n0
      D • k0 = D • (u0 - n0) + (dot3 a (u0 - n0)) • n0 ∧
      norm3 (D • k0) / d0 ≤ 3 * Real.sqrt 2 / Real.sqrt d0) ∧
    (∀ (r : ℝ), 0 ≤ r → r < 1 →
      (∫ s in (-1 : ℝ)..1, (1 - r * s) ^ (-(1 : ℝ) / 2)) =
        4 / (Real.sqrt (1 + r) + Real.sqrt (1 - r)) ∧
      (∫ s in (-1 : ℝ)..1, (1 - r * s) ^ (-(1 : ℝ) / 2)) ≤ 4) :=
  ⟨fun _ hm v => ⟨one_sub_normSq3_uRel hm v, norm3_uRel_lt_one hm v, qRel_ge_mass hm v⟩,
   fun _ hm _ v hn => ⟨two_mul_deficit_eq hm hn v, deficit_ge_lower hm hn v⟩,
   fun _ hm vhat => mass_norm_invariance hm vhat,
   fun _ E B hn => poynting_light_cone_algebra hn E B,
   fun _ _ _ hT hΛ E hE0 hdiff hode => energy_gronwall_ode hT hΛ E hE0 hdiff hode,
   fun _ _ hT E hE0 hdiff hode => energy_conservation_zero_deriv hT E hE0 hdiff hode,
   fun _ v0 a hn0 ha => initial_cone_kernel_bound hn0 v0 a ha,
   fun _ hr0 hr1 => universal_polar_integral hr0 hr1⟩

end RVMUnbounded

end

end
