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
public import RVMUnbounded.KinematicsEnergy
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Target 4: Bootstrap Strict Improvement, Geometric Ball-Exit Lemma, and Harmonic Doubling Divergence

Proofs of selected unconditional constant-selection, geometric Ball-Exit,
doubling-step, and harmonic-divergence estimates used in Theorem 5.1 Steps 1–2
and Equation (5.2).
-/

@[expose] public section

noncomputable section

namespace RVMUnbounded

/-! ### Step 1: Bootstrap Strict-Improvement Constants and Small-`w` Dichotomy -/

theorem bootstrap_strict_improvement {C_η : ℝ} (_hC : 0 < C_η) :
    let η : ℝ := 1 / 256
    let M : ℝ := max 32 (8 * C_η)
    let A : ℝ := max 1 (max (16 * C_η * M) (256 * C_η ^ 2))
    C_η + 2 * M * Real.sqrt η ≤ M / 4 ∧
    C_η * (M + Real.sqrt A) + 2 * A * η ≤ A / 4 ∧
    ∀ (P I S : ℝ), 0 ≤ P → 0 ≤ I → 0 ≤ S →
      (C_η + 2 * M * Real.sqrt η) * P * Real.sqrt I +
        (C_η * (M + Real.sqrt A) + 2 * A * η) * I * S ≤
        (1 / 4) * (M * P * Real.sqrt I + A * I * S) := by
  intro η M A
  have hsqrt_η : Real.sqrt η = 1 / 16 := by
    dsimp [η]
    rw [show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM_ge_32 : 32 ≤ M := le_max_left _ _
  have hM_ge_8C : 8 * C_η ≤ M := le_max_right _ _
  have hA_ge_1 : 1 ≤ A := le_max_left _ _
  have hA_ge_16CM : 16 * C_η * M ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA_ge_256C2 : 256 * C_η ^ 2 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : C_η + 2 * M * Real.sqrt η ≤ M / 4 := by
    rw [hsqrt_η]; linarith
  have hCsqrtA : C_η * Real.sqrt A ≤ A / 16 := by
    have hsq : (C_η * Real.sqrt A) ^ 2 ≤ (A / 16) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg A]
  have h2 : C_η * (M + Real.sqrt A) + 2 * A * η ≤ A / 4 := by
    dsimp [η]; nlinarith
  refine ⟨h1, h2, ?_⟩
  intro P I S hP hI hS
  have hPsqrt : 0 ≤ P * Real.sqrt I := mul_nonneg hP (Real.sqrt_nonneg I)
  have hIS : 0 ≤ I * S := mul_nonneg hI hS
  nlinarith

theorem bootstrap_small_w_dichotomy {w P I M A S : ℝ}
    (hw : 0 < w) (hwP : w ≤ P) (hI : 0 < I) (hM : 32 ≤ M) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hB : M * P * Real.sqrt I + A * I * S < 32 * w) :
    I ≤ (w / P) ^ 2 := by
  have hPpos : 0 < P := lt_of_lt_of_le hw hwP
  have hAIS : 0 ≤ A * I * S := mul_nonneg (mul_nonneg hA (le_of_lt hI)) hS
  have hMP : M * P * Real.sqrt I < 32 * w := by linarith
  have h32P : 32 * P * Real.sqrt I ≤ M * P * Real.sqrt I := by
    have hnn : 0 ≤ P * Real.sqrt I := mul_nonneg (le_of_lt hPpos) (Real.sqrt_nonneg I)
    nlinarith
  have hsqrt : Real.sqrt I ≤ w / P := by
    rw [le_div_iff₀ hPpos]
    linarith
  have hsq : (Real.sqrt I) ^ 2 ≤ (w / P) ^ 2 := by
    nlinarith [Real.sqrt_nonneg I, div_nonneg (le_of_lt hw) (le_of_lt hPpos)]
  rwa [Real.sq_sqrt (le_of_lt hI)] at hsq

/-! ### Step 2: Geometric Ball-Exit Lemma in `ℝ³` -/

private theorem continuousOn_norm3_comp {s t : ℝ} {γ : ℝ → Vec3}
    (hcont : ContinuousOn γ (Set.Icc s t)) :
    ContinuousOn (fun ζ => norm3 (γ ζ)) (Set.Icc s t) := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun ζ => γ ζ i) (Set.Icc s t) := fun i =>
    (continuous_apply i).comp_continuousOn hcont
  have hsq : ContinuousOn (fun ζ => normSq3 (γ ζ)) (Set.Icc s t) := by
    unfold normSq3 dot3
    exact (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
  unfold norm3
  exact Real.continuous_sqrt.comp_continuousOn hsq

private theorem continuous_left_limit_ge {s t α R : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc s t))
    (hsα : s < α) (hαt : α ≤ t)
    (hgt : ∀ ζ ∈ Set.Ico s α, R < f ζ) :
    R ≤ f α := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < R - f α := by linarith
  have hcw : ContinuousWithinAt f (Set.Icc s t) α := hcont α ⟨le_of_lt hsα, hαt⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδpos, hδ⟩ := hcw (R - f α) hε
  let ζ := max s (α - δ / 2)
  have hζ_ge_s : s ≤ ζ := le_max_left _ _
  have hζ_lt_α : ζ < α := max_lt hsα (by linarith)
  have hζ_mem : ζ ∈ Set.Icc s t := ⟨hζ_ge_s, le_trans (le_of_lt hζ_lt_α) hαt⟩
  have hdist : dist ζ α < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have hge : α - δ / 2 ≤ ζ := le_max_right _ _
    linarith
  have hval := hδ hζ_mem hdist
  rw [Real.dist_eq] at hval
  have hf_lt : f ζ < R := by linarith [(abs_lt.mp hval).2]
  linarith [hgt ζ ⟨hζ_ge_s, hζ_lt_α⟩]

private theorem continuous_right_limit_ge {s t β R : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc s t))
    (hsβ : s ≤ β) (hβt : β < t)
    (hgt : ∀ ζ ∈ Set.Ioc β t, R < f ζ) :
    R ≤ f β := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < R - f β := by linarith
  have hcw : ContinuousWithinAt f (Set.Icc s t) β := hcont β ⟨hsβ, le_of_lt hβt⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδpos, hδ⟩ := hcw (R - f β) hε
  let ζ := min t (β + δ / 2)
  have hζ_le_t : ζ ≤ t := min_le_left _ _
  have hβ_lt_ζ : β < ζ := lt_min hβt (by linarith)
  have hζ_mem : ζ ∈ Set.Icc s t := ⟨le_trans hsβ (le_of_lt hβ_lt_ζ), hζ_le_t⟩
  have hdist : dist ζ β < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hle : ζ ≤ β + δ / 2 := min_le_right _ _
    linarith
  have hval := hδ hζ_mem hdist
  rw [Real.dist_eq] at hval
  have hf_lt : f ζ < R := by linarith [(abs_lt.mp hval).2]
  linarith [hgt ζ ⟨hβ_lt_ζ, hζ_le_t⟩]

theorem geometric_ball_exit_lemma {n : ℕ} (hn : 5 ≤ n) {s t : ℝ} (hst : s ≤ t)
    (γ : ℝ → Vec3) (hcont : ContinuousOn γ (Set.Icc s t))
    (hdisp : (7 / 8 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ norm3 (γ t - γ s)) :
    ∃ a b : ℝ, s ≤ a ∧ a ≤ b ∧ b ≤ t ∧
      (2 : ℝ) ^ (n - 3) ≤ norm3 (γ b - γ a) ∧
      ∀ ζ ∈ Set.Icc a b, (2 : ℝ) ^ (n - 4) ≤ norm3 (γ ζ) := by
  let R : ℝ := (2 : ℝ) ^ (n - 4)
  have hR_pos : 0 < R := by positivity
  have hpow1 : (2 : ℝ) ^ (n - 1) = 8 * R := by
    dsimp [R]
    have h : n - 1 = (n - 4) + 3 := by omega
    rw [h, pow_add]; norm_num; ring
  have hpow3 : (2 : ℝ) ^ (n - 3) = 2 * R := by
    dsimp [R]
    have h : n - 3 = (n - 4) + 1 := by omega
    rw [h, pow_add]; norm_num; ring
  have hdispR : 7 * R ≤ norm3 (γ t - γ s) := by
    rw [hpow1] at hdisp; linarith
  let f : ℝ → ℝ := fun ζ => norm3 (γ ζ)
  have hf_cont : ContinuousOn f (Set.Icc s t) := continuousOn_norm3_comp hcont
  let S : Set ℝ := {ζ ∈ Set.Icc s t | f ζ ≤ R}
  by_cases hS : S.Nonempty
  · have hS_closed : IsClosed S := by
      have heq : S = Set.Icc s t ∩ f ⁻¹' Set.Iic R := rfl
      rw [heq]
      exact hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed (fun _ h => h.1)
    obtain ⟨α0, hα0_mem, hα0_min⟩ := hS_compact.exists_isMinOn hS continuousOn_id
    obtain ⟨β0, hβ0_mem, hβ0_max⟩ := hS_compact.exists_isMaxOn hS continuousOn_id
    have htri : norm3 (γ t - γ s) ≤
        norm3 (γ t - γ β0) + norm3 (γ β0 - γ α0) + norm3 (γ α0 - γ s) := by
      have hdecomp : γ t - γ s = (γ t - γ β0) + ((γ β0 - γ α0) + (γ α0 - γ s)) := by
        ext i; simp
      rw [hdecomp]
      calc norm3 ((γ t - γ β0) + ((γ β0 - γ α0) + (γ α0 - γ s)))
          ≤ norm3 (γ t - γ β0) + norm3 ((γ β0 - γ α0) + (γ α0 - γ s)) := norm3_add_le _ _
        _ ≤ norm3 (γ t - γ β0) + (norm3 (γ β0 - γ α0) + norm3 (γ α0 - γ s)) := by
            linarith [norm3_add_le (γ β0 - γ α0) (γ α0 - γ s)]
        _ = norm3 (γ t - γ β0) + norm3 (γ β0 - γ α0) + norm3 (γ α0 - γ s) := by ring
    have hmid : norm3 (γ β0 - γ α0) ≤ 2 * R := by
      have h1 := norm3_sub_le (γ β0) (γ α0)
      have hαR : norm3 (γ α0) ≤ R := hα0_mem.2
      have hβR : norm3 (γ β0) ≤ R := hβ0_mem.2
      linarith
    have hsum : 4 * R ≤ norm3 (γ α0 - γ s) + norm3 (γ t - γ β0) := by linarith
    by_cases hleft : 2 * R ≤ norm3 (γ α0 - γ s)
    · have hsα : s < α0 := by
        rcases eq_or_lt_of_le hα0_mem.1.1 with heq | hlt
        · exfalso
          rw [← heq] at hleft
          have hzero : norm3 (γ s - γ s) = 0 := by
            unfold norm3 normSq3 dot3; simp
          rw [hzero] at hleft
          linarith
        · exact hlt
      have hgt : ∀ ζ ∈ Set.Ico s α0, R < f ζ := by
        intro ζ hζ
        by_contra hle
        push Not at hle
        have hmem : ζ ∈ S := ⟨⟨hζ.1, le_trans (le_of_lt hζ.2) hα0_mem.1.2⟩, hle⟩
        have hle' : α0 ≤ ζ := hα0_min hmem
        linarith [hζ.2]
      have hα_ge : R ≤ f α0 := continuous_left_limit_ge hf_cont hsα hα0_mem.1.2 hgt
      refine ⟨s, α0, le_refl s, le_of_lt hsα, hα0_mem.1.2, by rw [hpow3]; exact hleft, ?_⟩
      intro ζ hζ
      rcases eq_or_lt_of_le hζ.2 with rfl | hlt
      · exact hα_ge
      · exact le_of_lt (hgt ζ ⟨hζ.1, hlt⟩)
    · have hright : 2 * R ≤ norm3 (γ t - γ β0) := by linarith
      have hβt : β0 < t := by
        rcases eq_or_lt_of_le hβ0_mem.1.2 with heq | hlt
        · exfalso
          rw [heq] at hright
          have hzero : norm3 (γ t - γ t) = 0 := by
            unfold norm3 normSq3 dot3; simp
          rw [hzero] at hright
          linarith
        · exact hlt
      have hgt : ∀ ζ ∈ Set.Ioc β0 t, R < f ζ := by
        intro ζ hζ
        by_contra hle
        push Not at hle
        have hmem : ζ ∈ S := ⟨⟨le_trans hβ0_mem.1.1 (le_of_lt hζ.1), hζ.2⟩, hle⟩
        have hle' : ζ ≤ β0 := hβ0_max hmem
        linarith [hζ.1]
      have hβ_ge : R ≤ f β0 := continuous_right_limit_ge hf_cont hβ0_mem.1.1 hβt hgt
      refine ⟨β0, t, hβ0_mem.1.1, le_of_lt hβt, le_refl t, by rw [hpow3]; exact hright, ?_⟩
      intro ζ hζ
      rcases eq_or_lt_of_le hζ.1 with rfl | hlt
      · exact hβ_ge
      · exact le_of_lt (hgt ζ ⟨hlt, hζ.2⟩)
  · refine ⟨s, t, le_refl s, hst, le_refl t, by rw [hpow3]; linarith, ?_⟩
    intro ζ hζ
    by_contra hlt
    push Not at hlt
    exact hS ⟨ζ, hζ, le_of_lt hlt⟩

/-! ### Step 2: Explicit Doubling-Time Step Bound and Harmonic Telescoping Divergence -/

theorem doubling_time_step_bound (n : ℕ) {M A Δ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hΔ : 0 ≤ Δ) :
    let L : ℝ := Real.log (2 + 2048 * (2 : ℝ) ^ n)
    let P : ℝ := 2048 * (2 : ℝ) ^ n
    (2 : ℝ) ^ ((n : ℤ) - 4) ≤ M * P * Real.sqrt Δ + (2 : ℝ) ^ 15 * A * P * L * Δ →
    min (1 / ((2 : ℝ) ^ 32 * M ^ 2)) (1 / ((2 : ℝ) ^ 31 * A * L)) ≤ Δ := by
  intro L P hineq
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hL_pos : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hpow : (2 : ℝ) ^ ((n : ℤ) - 4) = (2 : ℝ) ^ n / 16 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  rw [hpow] at hineq
  dsimp [P] at hineq
  have hdiv : (1 / 16 : ℝ) ≤ 2048 * M * Real.sqrt Δ + (2 : ℝ) ^ 15 * 2048 * A * L * Δ := by
    have hmul : (2 : ℝ) ^ n * (1 / 16 : ℝ) ≤
        (2 : ℝ) ^ n * (2048 * M * Real.sqrt Δ + (2 : ℝ) ^ 15 * 2048 * A * L * Δ) := by
      linarith
    exact le_of_mul_le_mul_left hmul h2n_pos
  by_cases h1 : (1 / 32 : ℝ) ≤ 2048 * M * Real.sqrt Δ
  · apply le_trans (min_le_left _ _)
    have hsqrt : 1 / ((2 : ℝ) ^ 16 * M) ≤ Real.sqrt Δ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsq : (1 / ((2 : ℝ) ^ 16 * M)) ^ 2 ≤ (Real.sqrt Δ) ^ 2 := by
      nlinarith [div_nonneg zero_le_one (show 0 ≤ (2 : ℝ) ^ 16 * M by positivity), Real.sqrt_nonneg Δ]
    rw [Real.sq_sqrt hΔ] at hsq
    calc 1 / ((2 : ℝ) ^ 32 * M ^ 2) = (1 / ((2 : ℝ) ^ 16 * M)) ^ 2 := by ring
      _ ≤ Δ := hsq
  · apply le_trans (min_le_right _ _)
    have h2 : (1 / 32 : ℝ) ≤ (2 : ℝ) ^ 15 * 2048 * A * L * Δ := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem harmonic_doubling_divergence {n0 N : ℕ} {c0 T0 : ℝ}
    (hN : n0 ≤ N) (hc0 : 0 < c0) (ts : ℕ → ℝ)
    (ht0 : 0 ≤ ts n0) (htN : ts N ≤ T0)
    (hstep : ∀ n ∈ Finset.Ioc n0 N, c0 / ((n : ℝ) + 1) ≤ ts n - ts (n - 1)) :
    c0 * Real.log (((N : ℝ) + 2) / ((n0 : ℝ) + 2)) ≤ T0 ∧
    (N : ℝ) ≤ ((n0 : ℝ) + 2) * Real.exp (T0 / c0) - 2 := by
  have hlog_step : ∀ n ∈ Finset.Ioc n0 N,
      c0 * (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) ≤ ts n - ts (n - 1) := by
    intro n hn
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog_le : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hpos1]; ring
      linarith
    have hmul : c0 * (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) ≤ c0 / ((n : ℝ) + 1) := by
      have h := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hc0)
      rwa [mul_one_div] at h
    exact le_trans hmul (hstep n hn)
  have hsum_le : ∑ n ∈ Finset.Ioc n0 N, c0 * (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Ioc n0 N, (ts n - ts (n - 1)) :=
    Finset.sum_le_sum hlog_step
  have htelesc_gen : ∀ (f : ℕ → ℝ) (a b : ℕ), a ≤ b →
      ∑ n ∈ Finset.Ioc a b, (f n - f (n - 1)) = f b - f a := by
    intro f a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ioc a m := by simp
      rw [hIoc, Finset.sum_insert hnot, ih]
      simp
  have hrhs_eq : ∑ n ∈ Finset.Ioc n0 N, (ts n - ts (n - 1)) = ts N - ts n0 :=
    htelesc_gen ts n0 N hN
  have hlhs_eq : ∑ n ∈ Finset.Ioc n0 N, (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) =
      Real.log ((N : ℝ) + 2) - Real.log ((n0 : ℝ) + 2) := by
    have h := htelesc_gen (fun k => Real.log ((k : ℝ) + 2)) n0 N hN
    convert h using 2 with n hn
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
      rw [Nat.cast_sub hn1]; push_cast; ring
    rw [hcast]
  rw [← Finset.mul_sum, hlhs_eq, hrhs_eq] at hsum_le
  have hpos_n0 : (0 : ℝ) < (n0 : ℝ) + 2 := by positivity
  have hpos_N : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [← Real.log_div (ne_of_gt hpos_N) (ne_of_gt hpos_n0)] at hsum_le
  have hmain : c0 * Real.log (((N : ℝ) + 2) / ((n0 : ℝ) + 2)) ≤ T0 := by linarith
  refine ⟨hmain, ?_⟩
  have hlog_div : Real.log (((N : ℝ) + 2) / ((n0 : ℝ) + 2)) ≤ T0 / c0 :=
    (le_div_iff₀ hc0).mpr (by linarith)
  have hexp := Real.exp_le_exp.mpr hlog_div
  rw [Real.exp_log (div_pos hpos_N hpos_n0)] at hexp
  have hmul := (div_le_iff₀ hpos_n0).mp hexp
  linarith

/-! ### Target 4 Assembly -/

public theorem target4_ball_exit_and_bootstrap_closure :
    (∀ (C_η : ℝ), 0 < C_η →
      let η : ℝ := 1 / 256
      let M : ℝ := max 32 (8 * C_η)
      let A : ℝ := max 1 (max (16 * C_η * M) (256 * C_η ^ 2))
      C_η + 2 * M * Real.sqrt η ≤ M / 4 ∧
      C_η * (M + Real.sqrt A) + 2 * A * η ≤ A / 4 ∧
      ∀ (P I S : ℝ), 0 ≤ P → 0 ≤ I → 0 ≤ S →
        (C_η + 2 * M * Real.sqrt η) * P * Real.sqrt I +
          (C_η * (M + Real.sqrt A) + 2 * A * η) * I * S ≤
          (1 / 4) * (M * P * Real.sqrt I + A * I * S)) ∧
    (∀ (w P I M A S : ℝ), 0 < w → w ≤ P → 0 < I → 32 ≤ M → 0 ≤ A → 0 ≤ S →
      M * P * Real.sqrt I + A * I * S < 32 * w → I ≤ (w / P) ^ 2) ∧
    (∀ (n : ℕ), 5 ≤ n → ∀ (s t : ℝ), s ≤ t → ∀ (γ : ℝ → Vec3),
      ContinuousOn γ (Set.Icc s t) →
      (7 / 8 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ norm3 (γ t - γ s) →
      ∃ a b : ℝ, s ≤ a ∧ a ≤ b ∧ b ≤ t ∧
        (2 : ℝ) ^ (n - 3) ≤ norm3 (γ b - γ a) ∧
        ∀ ζ ∈ Set.Icc a b, (2 : ℝ) ^ (n - 4) ≤ norm3 (γ ζ)) ∧
    (∀ (n : ℕ) (M A Δ : ℝ), 0 < M → 0 < A → 0 ≤ Δ →
      let L : ℝ := Real.log (2 + 2048 * (2 : ℝ) ^ n)
      let P : ℝ := 2048 * (2 : ℝ) ^ n
      (2 : ℝ) ^ ((n : ℤ) - 4) ≤ M * P * Real.sqrt Δ + (2 : ℝ) ^ 15 * A * P * L * Δ →
      min (1 / ((2 : ℝ) ^ 32 * M ^ 2)) (1 / ((2 : ℝ) ^ 31 * A * L)) ≤ Δ) ∧
    (∀ (n0 N : ℕ) (c0 T0 : ℝ), n0 ≤ N → 0 < c0 → ∀ (ts : ℕ → ℝ),
      0 ≤ ts n0 → ts N ≤ T0 →
      (∀ n ∈ Finset.Ioc n0 N, c0 / ((n : ℝ) + 1) ≤ ts n - ts (n - 1)) →
      c0 * Real.log (((N : ℝ) + 2) / ((n0 : ℝ) + 2)) ≤ T0 ∧
      (N : ℝ) ≤ ((n0 : ℝ) + 2) * Real.exp (T0 / c0) - 2) :=
  ⟨fun _ hC => bootstrap_strict_improvement hC,
   fun _ _ _ _ _ _ hw hwP hI hM hA hS hB => bootstrap_small_w_dichotomy hw hwP hI hM hA hS hB,
   fun _ hn _ _ hst γ hcont hdisp => geometric_ball_exit_lemma hn hst γ hcont hdisp,
   fun n _ _ _ hM hA hΔ => doubling_time_step_bound n hM hA hΔ,
   fun _ _ _ _ hN hc0 ts ht0 htN hstep => harmonic_doubling_divergence hN hc0 ts ht0 htN hstep⟩

end RVMUnbounded

end

end
