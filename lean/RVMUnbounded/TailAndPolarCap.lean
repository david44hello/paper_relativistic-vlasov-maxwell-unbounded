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
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Target 3: Tail-Suppression Exponents (`k > 2`), Polar-Cap Lumping, and External Magnetic Balance

Proofs of selected unconditional dyadic-exponent, geometric-sum, pointwise-balance,
and scalar absorption estimates used in Section 3 (Eq. (3.5)), Lemma 3.1,
Lemma 4.1(1), Proposition 4.4, and Appendix A.1.
-/

@[expose] public section

noncomputable section

namespace RVMUnbounded

theorem tail_initial_momentum_floor {P D p qv qin : ℝ}
    (_hD : 0 ≤ D) (hP : 1024 * (1 + D) ≤ P) (hp : P < p)
    (hqv : p / 128 ≤ qv) (hdisp : qv - D ≤ qin) :
    p / 256 ≤ qin := by
  linarith

theorem tail_eight_exponents {k : ℝ} (hk : 2 < k) :
    let δ := (k - 2) / 2
    0 < δ ∧
    δ ≤ k - 1 ∧
    δ ≤ (2 * k - 4) / 3 ∧
    δ ≤ 5 * (k - 2) / 6 ∧
    δ ≤ 3 * (k - 2) / 4 ∧
    δ < (5 * k - 8) / 6 ∧
    δ < (2 * k - 3) / 3 ∧
    δ < k - 2 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

theorem dyadic_tail_hasSum {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ) :
    HasSum (fun j : ℕ => ((2 : ℝ) ^ (j + 1) * P) ^ (-δ)) (P ^ (-δ) / ((2 : ℝ) ^ δ - 1)) := by
  have hPpos : 0 < P := by linarith
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
    exact inv_lt_one_of_one_lt₀ hgt
  have hgeom : HasSum (fun j : ℕ => r ^ j) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hmul : HasSum (fun j : ℕ => (r * P ^ (-δ)) * r ^ j) ((r * P ^ (-δ)) * (1 - r)⁻¹) :=
    hgeom.mul_left (r * P ^ (-δ))
  have hterm : (fun j : ℕ => ((2 : ℝ) ^ (j + 1) * P) ^ (-δ)) =
      (fun j : ℕ => (r * P ^ (-δ)) * r ^ j) := by
    funext j
    rw [Real.mul_rpow (by positivity) (le_of_lt hPpos)]
    rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num)]
    have hexp : ((j + 1 : ℕ) : ℝ) * (-δ) = (-δ) + (-δ) * (j : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    dsimp [r]
    ring
  have hsum_eq : (r * P ^ (-δ)) * (1 - r)⁻¹ = P ^ (-δ) / ((2 : ℝ) ^ δ - 1) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
    have h2gt : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
    have hr_eq : r = ((2 : ℝ) ^ δ)⁻¹ := Real.rpow_neg (by norm_num) δ
    have h1r_ne : 1 - r ≠ 0 := by linarith
    have h2sub_ne : (2 : ℝ) ^ δ - 1 ≠ 0 := by linarith
    have h2ne : (2 : ℝ) ^ δ ≠ 0 := ne_of_gt h2pos
    rw [hr_eq]
    field_simp [h2ne, h2sub_ne]
  rw [hterm, ← hsum_eq]
  exact hmul

theorem near_far_h_balance {a b h α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hα : 0 < α) (hβ : 0 < β) :
    min (a * h ^ α) (b * h ^ (-β)) ≤ a ^ (β / (α + β)) * b ^ (α / (α + β)) := by
  have hsum : 0 < α + β := by linarith
  have h1 : 0 < β / (α + β) := div_pos hβ hsum
  have h2 : 0 < α / (α + β) := div_pos hα hsum
  have hwa : 0 ≤ a * h ^ α := mul_nonneg (le_of_lt ha) (Real.rpow_nonneg (le_of_lt hh) _)
  have hwb : 0 ≤ b * h ^ (-β) := mul_nonneg (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hh) _)
  have hm_nonneg : 0 ≤ min (a * h ^ α) (b * h ^ (-β)) := le_min hwa hwb
  have hpow1 : (min (a * h ^ α) (b * h ^ (-β))) ^ (β / (α + β)) ≤ (a * h ^ α) ^ (β / (α + β)) :=
    Real.rpow_le_rpow hm_nonneg (min_le_left _ _) (le_of_lt h1)
  have hpow2 : (min (a * h ^ α) (b * h ^ (-β))) ^ (α / (α + β)) ≤ (b * h ^ (-β)) ^ (α / (α + β)) :=
    Real.rpow_le_rpow hm_nonneg (min_le_right _ _) (le_of_lt h2)
  have hprod := mul_le_mul hpow1 hpow2
    (Real.rpow_nonneg hm_nonneg _) (Real.rpow_nonneg hwa _)
  have hlhs : (min (a * h ^ α) (b * h ^ (-β))) ^ (β / (α + β)) *
      (min (a * h ^ α) (b * h ^ (-β))) ^ (α / (α + β)) =
      min (a * h ^ α) (b * h ^ (-β)) := by
    rcases eq_or_lt_of_le hm_nonneg with h0 | hpos
    · rw [← h0, Real.zero_rpow (ne_of_gt h1), zero_mul]
    · rw [← Real.rpow_add hpos]
      have hadd : β / (α + β) + α / (α + β) = 1 := by field_simp [ne_of_gt hsum]; ring
      rw [hadd, Real.rpow_one]
  have hrhs : (a * h ^ α) ^ (β / (α + β)) * (b * h ^ (-β)) ^ (α / (α + β)) =
      a ^ (β / (α + β)) * b ^ (α / (α + β)) := by
    rw [Real.mul_rpow (le_of_lt ha) (Real.rpow_nonneg (le_of_lt hh) _),
        Real.mul_rpow (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hh) _),
        ← Real.rpow_mul (le_of_lt hh), ← Real.rpow_mul (le_of_lt hh)]
    have hmul_assoc : a ^ (β / (α + β)) * h ^ (α * (β / (α + β))) *
        (b ^ (α / (α + β)) * h ^ (-β * (α / (α + β)))) =
        (a ^ (β / (α + β)) * b ^ (α / (α + β))) *
        (h ^ (α * (β / (α + β))) * h ^ (-β * (α / (α + β)))) := by ring
    rw [hmul_assoc, ← Real.rpow_add hh]
    have hzero : α * (β / (α + β)) + -β * (α / (α + β)) = 0 := by ring
    rw [hzero, Real.rpow_zero, mul_one]
  rw [hlhs, hrhs] at hprod
  exact hprod

theorem polar_cap_empty_small_sector {P p θ φ κ : ℝ}
    (hp64 : 64 ≤ p) (hpP : p ≤ P) (hθ : 1 / p ≤ θ)
    (hφ0 : 0 ≤ φ) (hφ : φ < (1 / 4) / P) (hκ : κ ≤ 1 / 4) :
    κ * φ < θ := by
  have hp_pos : 0 < p := by linarith
  have hP_pos : 0 < P := by linarith
  have hinv : 1 / P ≤ 1 / p := one_div_le_one_div_of_le hp_pos hpP
  have h1 : κ * φ ≤ (1 / 4) * φ := mul_le_mul_of_nonneg_right hκ hφ0
  have h2 : (1 / 4) * φ < (1 / 4) * ((1 / 4) / P) := by nlinarith
  have h3 : (1 / 4) * ((1 / 4) / P) < 1 / P := by
    have hpos : 0 < 1 / P := one_div_pos.mpr hP_pos
    have heq : (1 / 4 : ℝ) * ((1 / 4) / P) = (1 / 16) * (1 / P) := by ring
    rw [heq]
    linarith
  linarith

theorem bulk_tail_transition_bound {k I P : ℝ}
    (hk : 3 < k) (hI0 : 0 < I) (hI1 : I ≤ 1) (hP : 1 ≤ P) :
    I * P ^ (3 - k) ≤ P * Real.sqrt I := by
  have hI_le_sqrt : I ≤ Real.sqrt I := by
    have hsq : I ^ 2 ≤ I := by nlinarith
    have h1 : I ≤ Real.sqrt (I ^ 2) := by rw [Real.sqrt_sq (le_of_lt hI0)]
    exact le_trans h1 (Real.sqrt_le_sqrt hsq)
  have hP_le : P ^ (3 - k) ≤ P := by
    calc P ^ (3 - k) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      _ = P := Real.rpow_one P
  have hPpow_nonneg : 0 ≤ P ^ (3 - k) := Real.rpow_nonneg (by linarith) _
  calc I * P ^ (3 - k) ≤ Real.sqrt I * P :=
        mul_le_mul hI_le_sqrt hP_le hPpow_nonneg (Real.sqrt_nonneg I)
    _ = P * Real.sqrt I := mul_comm _ _

theorem bulk_ext_magnetic_bound {I P : ℝ}
    (hI0 : 0 < I) (hI1 : I ≤ 1) (hP : 1 ≤ P) :
    I * P ^ ((2 : ℝ) / 3) ≤ P * Real.sqrt I := by
  have hI_le_sqrt : I ≤ Real.sqrt I := by
    have hsq : I ^ 2 ≤ I := by nlinarith
    have h1 : I ≤ Real.sqrt (I ^ 2) := by rw [Real.sqrt_sq (le_of_lt hI0)]
    exact le_trans h1 (Real.sqrt_le_sqrt hsq)
  have hP_le : P ^ ((2 : ℝ) / 3) ≤ P := by
    calc P ^ ((2 : ℝ) / 3) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = P := Real.rpow_one P
  have hPpow_nonneg : 0 ≤ P ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  calc I * P ^ ((2 : ℝ) / 3) ≤ Real.sqrt I * P :=
        mul_le_mul hI_le_sqrt hP_le hPpow_nonneg (Real.sqrt_nonneg I)
    _ = P * Real.sqrt I := mul_comm _ _

/-! ### Target 3 Assembly -/

public theorem target3_tail_suppression_and_polar_cap :
    (∀ (P D p qv qin : ℝ), 0 ≤ D → 1024 * (1 + D) ≤ P → P < p →
      p / 128 ≤ qv → qv - D ≤ qin → p / 256 ≤ qin) ∧
    (∀ (k : ℝ), 2 < k →
      let δ := (k - 2) / 2
      0 < δ ∧
      δ ≤ k - 1 ∧
      δ ≤ (2 * k - 4) / 3 ∧
      δ ≤ 5 * (k - 2) / 6 ∧
      δ ≤ 3 * (k - 2) / 4 ∧
      δ < (5 * k - 8) / 6 ∧
      δ < (2 * k - 3) / 3 ∧
      δ < k - 2) ∧
    (∀ (P δ : ℝ), 1 ≤ P → 0 < δ →
      HasSum (fun j : ℕ => ((2 : ℝ) ^ (j + 1) * P) ^ (-δ)) (P ^ (-δ) / ((2 : ℝ) ^ δ - 1))) ∧
    (∀ (a b h α β : ℝ), 0 < a → 0 < b → 0 < h → 0 < α → 0 < β →
      min (a * h ^ α) (b * h ^ (-β)) ≤ a ^ (β / (α + β)) * b ^ (α / (α + β))) ∧
    (∀ (P p θ φ κ : ℝ), 64 ≤ p → p ≤ P → 1 / p ≤ θ → 0 ≤ φ → φ < (1 / 4) / P → κ ≤ 1 / 4 →
      κ * φ < θ) ∧
    (∀ (k I P : ℝ), 3 < k → 0 < I → I ≤ 1 → 1 ≤ P →
      I * P ^ (3 - k) ≤ P * Real.sqrt I) ∧
    (∀ (I P : ℝ), 0 < I → I ≤ 1 → 1 ≤ P →
      I * P ^ ((2 : ℝ) / 3) ≤ P * Real.sqrt I) :=
  ⟨fun _ _ _ _ _ hD hP hp hqv hdisp => tail_initial_momentum_floor hD hP hp hqv hdisp,
   fun _ hk => tail_eight_exponents hk,
   fun _ _ hP hδ => dyadic_tail_hasSum hP hδ,
   fun _ _ _ _ _ ha hb hh hα hβ => near_far_h_balance ha hb hh hα hβ,
   fun _ _ _ _ _ hp64 hpP hθ hφ0 hφ hκ => polar_cap_empty_small_sector hp64 hpP hθ hφ0 hφ hκ,
   fun _ _ _ hk hI0 hI1 hP => bulk_tail_transition_bound hk hI0 hI1 hP,
   fun _ _ hI0 hI1 hP => bulk_ext_magnetic_bound hI0 hI1 hP⟩

end RVMUnbounded

end

end
