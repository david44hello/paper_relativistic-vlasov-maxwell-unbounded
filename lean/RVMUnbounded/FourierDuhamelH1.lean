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
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 7.1: Transverse Fourier–Duhamel `H¹` Mode Algebra and `k > 3` Dyadic Shell Summability

Unconditional proofs of the real-mode transverse Maxwell energy identities, sharp pointwise
multiplier bounds for `a_{σ,α}(n, v)`, Plancherel shell product identity, and dyadic shell
summability `∑_j (2^j m_max)^{3 - k} √(log (2 + 2^j m_max))` for every `k > 3` and `m_max > 0`
in Theorem 7.1 Step 2 of
*3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.
-/

namespace RVMUnbounded

@[expose] public section

noncomputable section

/-! ### Part 1: Transverse Maxwell Mode Energy Algebra (Real Components) -/

theorem maxwell_mode_energy_identities (n E B : Vec3) (hn : IsUnitVec3 n) :
    normSq3 (maxwellMode 1 n E B) + normSq3 (maxwellMode (-1) n E B) =
      2 * (normSq3 (transverseProj n E) + normSq3 (transverseProj n B)) ∧
    normSq3 E = normSq3 (transverseProj n E) + (dot3 n E) ^ 2 ∧
    normSq3 (cross3 n B) = normSq3 (transverseProj n B) := by
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [IsUnitVec3, normSq3, dot3] using hn
  have hcross : normSq3 (cross3 n B) = normSq3 (transverseProj n B) := by
    simp only [cross3, transverseProj, normSq3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      ((B 0 * B 0 + B 1 * B 1 + B 2 * B 2) - (n 0 * B 0 + n 1 * B 1 + n 2 * B 2) ^ 2) * hn'
  have hpara : normSq3 (maxwellMode 1 n E B) + normSq3 (maxwellMode (-1) n E B) =
      2 * (normSq3 (transverseProj n E) + normSq3 (cross3 n B)) := by
    simp only [maxwellMode, normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨by rw [hpara, hcross], ?_, hcross⟩
  simp only [transverseProj, normSq3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(n 0 * E 0 + n 1 * E 1 + n 2 * E 2) ^ 2 * hn'

/-! ### Part 2: Sharp Pointwise Bounds on the Fourier–Duhamel Multiplier `a_{σ,α}(n, v)` -/

theorem duhamel_multiplier_bounds (m σ : ℝ) (hm : 0 < m) (hσ : σ = 1 ∨ σ = -1)
    (n v : Vec3) (hn : IsUnitVec3 n) :
    let d_σ := 1 + σ * dot3 n (uRel m v)
    m ^ 2 / (2 * (qRel m v) ^ 2) ≤ d_σ ∧
    normSq3 (transverseProj n (uRel m v)) ≤ 2 * d_σ ∧
    norm3 (duhamelMultiplier σ m n v) ≤ Real.sqrt 2 / Real.sqrt d_σ := by
  intro d_σ
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hqpos : 0 < qRel m v := by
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
  have h2d : 2 * d_σ = normSq3 (n + σ • uRel m v) + m ^ 2 / (qRel m v) ^ 2 := by
    have h1 : normSq3 (n + σ • uRel m v) =
        normSq3 n + 2 * σ * dot3 n (uRel m v) + σ ^ 2 * normSq3 (uRel m v) := by
      simp only [normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hn1 : normSq3 n = 1 := hn
    rw [h1, hn1, hσsq, one_mul, hu_sq]
    dsimp only [d_σ]
    ring
  have hns_nonneg : 0 ≤ normSq3 (n + σ • uRel m v) := by
    simp only [normSq3, dot3]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hd_ge : m ^ 2 / (2 * (qRel m v) ^ 2) ≤ d_σ := by
    have h1 : m ^ 2 / (qRel m v) ^ 2 ≤ 2 * d_σ := by linarith
    have : m ^ 2 / (2 * (qRel m v) ^ 2) = (m ^ 2 / (qRel m v) ^ 2) / 2 := by ring
    linarith
  have hd_pos : 0 < d_σ := lt_of_lt_of_le (div_pos (sq_pos_of_pos hm) (by positivity)) hd_ge
  have hdot_le : |dot3 n (uRel m v)| ≤ 1 := by
    have hcs : (dot3 n (uRel m v)) ^ 2 ≤ normSq3 n * normSq3 (uRel m v) := by
      simp only [dot3, normSq3]
      nlinarith [sq_nonneg (n 0 * uRel m v 1 - n 1 * uRel m v 0),
                 sq_nonneg (n 0 * uRel m v 2 - n 2 * uRel m v 0),
                 sq_nonneg (n 1 * uRel m v 2 - n 2 * uRel m v 1)]
    have hn1 : normSq3 n = 1 := hn
    have hu_le1 : normSq3 (uRel m v) ≤ 1 := by
      rw [hu_sq]
      linarith [div_nonneg (sq_nonneg m) (sq_nonneg (qRel m v))]
    have hsq1 : (dot3 n (uRel m v)) ^ 2 ≤ 1 := by nlinarith
    rw [← sq_abs] at hsq1
    nlinarith [abs_nonneg (dot3 n (uRel m v))]
  have hproj_eq : normSq3 (transverseProj n (uRel m v)) =
      normSq3 (uRel m v) - (dot3 n (uRel m v)) ^ 2 := by
    have hdecomp := (maxwell_mode_energy_identities n (uRel m v) 0 hn).2.1
    linarith
  have hproj_le : normSq3 (transverseProj n (uRel m v)) ≤ 2 * d_σ := by
    rw [hproj_eq, hu_sq]
    have hdiff : 1 - (dot3 n (uRel m v)) ^ 2 = d_σ * (1 - σ * dot3 n (uRel m v)) := by
      dsimp only [d_σ]
      have : (σ * dot3 n (uRel m v)) ^ 2 = (dot3 n (uRel m v)) ^ 2 := by
        rw [mul_pow, hσsq, one_mul]
      nlinarith
    have h1m : 1 - σ * dot3 n (uRel m v) ≤ 2 := by
      have : -1 ≤ σ * dot3 n (uRel m v) := by
        have h := abs_le.1 hdot_le
        rcases hσ with rfl | rfl <;> linarith
      linarith
    have hprod : d_σ * (1 - σ * dot3 n (uRel m v)) ≤ 2 * d_σ := by nlinarith
    have hmq : 0 ≤ m ^ 2 / (qRel m v) ^ 2 := div_nonneg (sq_nonneg m) (sq_nonneg _)
    linarith
  refine ⟨hd_ge, hproj_le, ?_⟩
  have hden_eq : σ + dot3 n (uRel m v) = σ * d_σ := by
    dsimp only [d_σ]
    have : σ * (σ * dot3 n (uRel m v)) = dot3 n (uRel m v) := by
      rw [← mul_assoc, ← sq, hσsq, one_mul]
    linarith [show σ * (1 + σ * dot3 n (uRel m v)) = σ + σ * (σ * dot3 n (uRel m v)) by ring]
  have hnorm_smul : norm3 (duhamelMultiplier σ m n v) =
      |σ + dot3 n (uRel m v)|⁻¹ * norm3 (transverseProj n (uRel m v)) := by
    let c : ℝ := (σ + dot3 n (uRel m v))⁻¹
    let w : Vec3 := transverseProj n (uRel m v)
    change norm3 (c • w) = |σ + dot3 n (uRel m v)|⁻¹ * norm3 w
    have hns : normSq3 (c • w) = c ^ 2 * normSq3 w := by
      simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [norm3, hns, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, c, abs_inv]
  rw [hnorm_smul, hden_eq, abs_mul, hσabs, one_mul, abs_of_pos hd_pos]
  have hsqrt_proj : norm3 (transverseProj n (uRel m v)) ≤ Real.sqrt (2 * d_σ) :=
    Real.sqrt_le_sqrt hproj_le
  have hsqrt_mul : Real.sqrt (2 * d_σ) = Real.sqrt 2 * Real.sqrt d_σ :=
    Real.sqrt_mul (by norm_num) d_σ
  have hsqrt_d_pos : 0 < Real.sqrt d_σ := Real.sqrt_pos.2 hd_pos
  have hsimpl : d_σ⁻¹ * (Real.sqrt 2 * Real.sqrt d_σ) = Real.sqrt 2 / Real.sqrt d_σ := by
    have hdsq : Real.sqrt d_σ * Real.sqrt d_σ = d_σ := Real.mul_self_sqrt (le_of_lt hd_pos)
    field_simp [ne_of_gt hd_pos, ne_of_gt hsqrt_d_pos]
    nlinarith [hdsq]
  calc
    d_σ⁻¹ * norm3 (transverseProj n (uRel m v))
        ≤ d_σ⁻¹ * Real.sqrt (2 * d_σ) :=
          mul_le_mul_of_nonneg_left hsqrt_proj (inv_nonneg.2 (le_of_lt hd_pos))
    _ = Real.sqrt 2 / Real.sqrt d_σ := by rw [hsqrt_mul, hsimpl]

/-! ### Parts 3 and 4: Plancherel Shell Product and Unconditional `k > 3` Dyadic Shell Summability -/

theorem shell_plancherel_product (P k : ℝ) (hP : 0 < P) :
    (P ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (2 + P))) * P ^ ((3 : ℝ) / 2 - k) =
      P ^ (3 - k) * Real.sqrt (Real.log (2 + P)) := by
  have hadd : P ^ ((3 : ℝ) / 2) * P ^ ((3 : ℝ) / 2 - k) = P ^ (3 - k) := by
    rw [← Real.rpow_add hP]
    congr 1
    ring
  calc
    (P ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (2 + P))) * P ^ ((3 : ℝ) / 2 - k)
        = (P ^ ((3 : ℝ) / 2) * P ^ ((3 : ℝ) / 2 - k)) * Real.sqrt (Real.log (2 + P)) := by ring
    _ = P ^ (3 - k) * Real.sqrt (Real.log (2 + P)) := by rw [hadd]

/-- Elementary log-to-power bound: for `x > 0` and `δ > 0`, `log x ≤ x ^ δ / δ`. -/
theorem log_le_rpow_div_elem {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

theorem fourier_duhamel_shells_summable (k mMax : ℝ) (hk : 3 < k) (hmMax : 0 < mMax) :
    Summable (fun j : ℕ =>
      ((2 : ℝ) ^ j * mMax) ^ (3 - k) * Real.sqrt (Real.log (2 + (2 : ℝ) ^ j * mMax))) := by
  set δ : ℝ := (k - 3) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set α : ℝ := 3 * (k - 3) / 4
  have hα : 0 < α := by dsimp only [α]; linarith
  set A : ℝ := 2 / mMax + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  set C : ℝ := Real.sqrt (A ^ δ / δ) * mMax ^ (-α)
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr0 : 0 ≤ r := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun j : ℕ => C * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hgeom
  · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by positivity) _)) (Real.sqrt_nonneg _)
  · set x : ℝ := (2 : ℝ) ^ j * mMax
    have hx_ge_m : mMax ≤ x := by
      dsimp only [x]
      exact le_mul_of_one_le_left (le_of_lt hmMax) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hx_pos : 0 < x := lt_of_lt_of_le hmMax hx_ge_m
    have h2x_le : 2 + x ≤ A * x := by
      dsimp only [A]
      have : 2 ≤ (2 / mMax) * x := by
        have := mul_le_mul_of_nonneg_left hx_ge_m (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hmMax))
        rwa [div_mul_cancel₀ _ (ne_of_gt hmMax)] at this
      linarith
    have hlog_le : Real.log (2 + x) ≤ (A ^ δ / δ) * x ^ δ := by
      have h1 : Real.log (2 + x) ≤ Real.log (A * x) :=
        Real.log_le_log (by linarith) h2x_le
      have h2 : Real.log (A * x) ≤ (A * x) ^ δ / δ :=
        log_le_rpow_div_elem (mul_pos hA hx_pos) hδ
      rw [Real.mul_rpow (le_of_lt hA) (le_of_lt hx_pos)] at h2
      have : A ^ δ * x ^ δ / δ = (A ^ δ / δ) * x ^ δ := by ring
      linarith
    have hsqrt_le : Real.sqrt (Real.log (2 + x)) ≤ Real.sqrt (A ^ δ / δ) * x ^ (δ / 2) := by
      have h1 : Real.sqrt (Real.log (2 + x)) ≤ Real.sqrt ((A ^ δ / δ) * x ^ δ) :=
        Real.sqrt_le_sqrt hlog_le
      rw [Real.sqrt_mul (div_nonneg (le_of_lt (Real.rpow_pos_of_pos hA δ)) (le_of_lt hδ))] at h1
      have hxs : Real.sqrt (x ^ δ) = x ^ (δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hx_pos)]
        congr 1
        ring
      rwa [hxs] at h1
    have hpow_comb : x ^ (3 - k) * x ^ (δ / 2) = x ^ (-α) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      dsimp only [δ, α]
      ring
    have hx_split : x ^ (-α) = mMax ^ (-α) * r ^ j := by
      dsimp only [x]
      rw [Real.mul_rpow (by positivity) (le_of_lt hmMax)]
      have h2j : ((2 : ℝ) ^ j) ^ (-α) = r ^ j := by
        dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h2j, mul_comm]
    calc
      x ^ (3 - k) * Real.sqrt (Real.log (2 + x))
          ≤ x ^ (3 - k) * (Real.sqrt (A ^ δ / δ) * x ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt (Real.rpow_pos_of_pos hx_pos _))
      _ = Real.sqrt (A ^ δ / δ) * (x ^ (3 - k) * x ^ (δ / 2)) := by ring
      _ = Real.sqrt (A ^ δ / δ) * x ^ (-α) := by rw [hpow_comb]
      _ = C * r ^ j := by rw [hx_split]; dsimp only [C]; ring

/-! ### Top-Level Target 8 Theorem -/

/-- **Theorem 7.1 Step 2 (`FourierDuhamelH1`, Transverse Maxwell Algebra and `k > 3` Dyadic Shell Summability — Unconditional).** -/
theorem target8_thm71_fourier_duhamel_h1_shells :
    (∀ (n E B : Vec3), IsUnitVec3 n →
      normSq3 (maxwellMode 1 n E B) + normSq3 (maxwellMode (-1) n E B) =
        2 * (normSq3 (transverseProj n E) + normSq3 (transverseProj n B)) ∧
      normSq3 E = normSq3 (transverseProj n E) + (dot3 n E) ^ 2 ∧
      normSq3 (cross3 n B) = normSq3 (transverseProj n B)) ∧
    (∀ (m σ : ℝ), 0 < m → (σ = 1 ∨ σ = -1) → ∀ (n v : Vec3), IsUnitVec3 n →
      let d_σ := 1 + σ * dot3 n (uRel m v)
      m ^ 2 / (2 * (qRel m v) ^ 2) ≤ d_σ ∧
      normSq3 (transverseProj n (uRel m v)) ≤ 2 * d_σ ∧
      norm3 (duhamelMultiplier σ m n v) ≤ Real.sqrt 2 / Real.sqrt d_σ) ∧
    (∀ (P k : ℝ), 0 < P →
      (P ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (2 + P))) * P ^ ((3 : ℝ) / 2 - k) =
        P ^ (3 - k) * Real.sqrt (Real.log (2 + P))) ∧
    (∀ (k mMax : ℝ), 3 < k → 0 < mMax →
      Summable (fun j : ℕ =>
        ((2 : ℝ) ^ j * mMax) ^ (3 - k) * Real.sqrt (Real.log (2 + (2 : ℝ) ^ j * mMax)))) := by
  exact ⟨maxwell_mode_energy_identities, duhamel_multiplier_bounds, shell_plancherel_product,
    fourier_duhamel_shells_summable⟩

end

end

end RVMUnbounded
