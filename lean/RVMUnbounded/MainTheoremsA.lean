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
public import RVMUnbounded.SignedAndMollifier
public import RVMUnbounded.BootstrapBallExit
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Target 5: Quantitative `R`-Uniform Displacement Ceiling, Tail Propagation, `H¹` Shell Summability, and External-Field Energy Closure

Derives a single `R`-independent physical displacement ceiling `D(T)` from per-horizon
doubling-time gap sequences (using Target 4's harmonic telescoping theorem), propagates
pointwise polynomial and exponential envelopes along `|v - v_in| ≤ D(T)`, establishes
unconditional `k > 3` Fourier–Duhamel dyadic shell summability, and proves scalar
original-variable energy Grönwall and exact `E_ext = 0` conservation.
-/

@[expose] public section

noncomputable section

namespace RVMUnbounded

/-- Unconditional `k > 3` dyadic shell summability for `P_j = 2^j m_max` (Theorem 7.1 Step 2),
proved locally to keep Target 5 independent of other implementation modules. -/
theorem fourier_duhamel_shell_summable_kgt3 {k mMax : ℝ} (hk : 3 < k) (hm : 0 < mMax) :
    Summable (fun j : ℕ =>
      ((2 : ℝ) ^ j * mMax) ^ (3 - k) * Real.sqrt (Real.log (2 + (2 : ℝ) ^ j * mMax))) := by
  let δ : ℝ := k - 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let A : ℝ := 2 / mMax + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := A ^ (δ / 2) * mMax ^ (-(δ / 2)) / Real.sqrt δ
  let r : ℝ := (2 : ℝ) ^ (-(δ / 2))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith))
  have hdom : Summable (fun j : ℕ => C * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  · let P : ℝ := (2 : ℝ) ^ j * mMax
    have hPpos : 0 < P := by dsimp [P]; positivity
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2P_le : 2 + P ≤ A * P := by
      dsimp [A, P]
      have hmul : 2 ≤ (2 / mMax) * ((2 : ℝ) ^ j * mMax) := by
        have hmne : mMax ≠ 0 := ne_of_gt hm
        have heq : (2 / mMax) * ((2 : ℝ) ^ j * mMax) = 2 * (2 : ℝ) ^ j := by field_simp [hmne]
        rw [heq]; linarith
      linarith
    have hlog_le : Real.log (2 + P) ≤ (2 + P) ^ δ / δ := by
      have hx : 0 < 2 + P := by linarith
      have hxp : 0 < (2 + P) ^ δ := Real.rpow_pos_of_pos hx δ
      have h1 := Real.log_le_sub_one_of_pos hxp
      rw [Real.log_rpow hx] at h1
      rw [le_div_iff₀ hδ]
      linarith
    have hlog_le2 : Real.log (2 + P) ≤ (A * P) ^ δ / δ :=
      le_trans hlog_le (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) h2P_le (le_of_lt hδ)) (le_of_lt hδ))
    have hsqrt_le : Real.sqrt (Real.log (2 + P)) ≤ (A * P) ^ (δ / 2) / Real.sqrt δ := by
      have h1 := Real.sqrt_le_sqrt hlog_le2
      rw [Real.sqrt_div (Real.rpow_nonneg (mul_nonneg (le_of_lt hA) (le_of_lt hPpos)) _)] at h1
      have hsq : Real.sqrt ((A * P) ^ δ) = (A * P) ^ (δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (le_of_lt hA) (le_of_lt hPpos))]
        congr 1; ring
      rwa [hsq] at h1
    have hmul_le : P ^ (3 - k) * Real.sqrt (Real.log (2 + P)) ≤
        P ^ (3 - k) * ((A * P) ^ (δ / 2) / Real.sqrt δ) :=
      mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg (le_of_lt hPpos) _)
    refine le_trans hmul_le ?_
    have hrhs_eq : P ^ (3 - k) * ((A * P) ^ (δ / 2) / Real.sqrt δ) = C * r ^ j := by
      rw [Real.mul_rpow (le_of_lt hA) (le_of_lt hPpos)]
      have hPcomb : P ^ (3 - k) * P ^ (δ / 2) = P ^ (-(δ / 2)) := by
        rw [← Real.rpow_add hPpos]
        congr 1; dsimp [δ]; ring
      have hPsplit : P ^ (-(δ / 2)) = r ^ j * mMax ^ (-(δ / 2)) := by
        dsimp [P, r]
        rw [Real.mul_rpow (by positivity) (le_of_lt hm),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      dsimp [C]
      calc P ^ (3 - k) * (A ^ (δ / 2) * P ^ (δ / 2) / Real.sqrt δ)
          = (P ^ (3 - k) * P ^ (δ / 2)) * (A ^ (δ / 2) / Real.sqrt δ) := by ring
        _ = (r ^ j * mMax ^ (-(δ / 2))) * (A ^ (δ / 2) / Real.sqrt δ) := by rw [hPcomb, hPsplit]
        _ = A ^ (δ / 2) * mMax ^ (-(δ / 2)) / Real.sqrt δ * r ^ j := by ring
    exact le_of_eq hrhs_eq

/-! ### Target 5 Assembly -/

public theorem target5_thm12_and_thm14_global_k_gt_3_and_external_fields :
    ∀ (ctx : RVMExternalContext) (datum : AdmissibleDatum ctx)
      (data : DisplacementAndEnergyData ctx datum),
      (∀ (T : ℝ), 0 ≤ T →
        let Nmax : ℕ := max (data.n0 T) (Nat.floor (((data.n0 T : ℝ) + 2) * Real.exp (T / data.c0 T) - 2))
        let D_T : ℝ := ctx.mMax * (2 : ℝ) ^ (Nmax + 1)
        0 < D_T ∧
        (∀ (R : ℝ), 1 ≤ R → data.dispPhys T R ≤ D_T) ∧
        (∀ (R : ℝ), 1 ≤ R → ∀ (v vin : Vec3) (fVal : ℝ),
          let ε_R : ℝ := (2 * R)⁻¹
          norm3 (v - vin) ≤ D_T →
          0 ≤ fVal →
          fVal ≤ (1 + ε_R) ^ datum.k * datum.C0 * (japaneseBracket vin) ^ (-datum.k) →
          fVal ≤ (1 + ε_R) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) ∧
          (1 + ε_R) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) ≤
            (2 : ℝ) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k)) ∧
        (∀ (m γ R : ℝ), 0 < m → 0 < γ → 1 ≤ R → ∀ (v vin : Vec3),
          let ε_R : ℝ := (2 * R)⁻¹
          norm3 (v - vin) ≤ D_T →
          Real.exp (γ * qRel m v) * Real.exp (γ * ε_R) ≤
            Real.exp (γ * (ε_R + D_T)) * Real.exp (γ * qRel m vin) ∧
          Real.exp (γ * (ε_R + D_T)) * Real.exp (γ * qRel m vin) ≤
            Real.exp (γ * (1 + D_T)) * Real.exp (γ * qRel m vin))) ∧
      (∀ (γ : ℝ),
        Filter.Tendsto (fun R : ℝ => (1 + (2 * R)⁻¹) ^ datum.k) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun R : ℝ => Real.exp (γ * (2 * R)⁻¹)) Filter.atTop (nhds 1)) ∧
      (Summable (fun j : ℕ =>
        ((2 : ℝ) ^ j * ctx.mMax) ^ (3 - datum.k) *
          Real.sqrt (Real.log (2 + (2 : ℝ) ^ j * ctx.mMax)))) ∧
      (∀ (T : ℝ), 0 ≤ T → ∀ t ∈ Set.Icc 0 T,
        data.energyTraj t ≤ datum.H0 * Real.exp (lambdaExt ctx T * t)) ∧
      (ctx.zeroExternalElectric → ∀ (T : ℝ), 0 ≤ T → ∀ t ∈ Set.Icc 0 T,
        data.energyTraj t = datum.H0) := by
  intro ctx datum data
  have hmMax_pos : 0 < ctx.mMax := lt_of_lt_of_le ctx.hmMinPos ctx.hmOrder
  have h1 : ∀ (T : ℝ), 0 ≤ T →
      let Nmax : ℕ := max (data.n0 T) (Nat.floor (((data.n0 T : ℝ) + 2) * Real.exp (T / data.c0 T) - 2))
      let D_T : ℝ := ctx.mMax * (2 : ℝ) ^ (Nmax + 1)
      0 < D_T ∧
      (∀ (R : ℝ), 1 ≤ R → data.dispPhys T R ≤ D_T) ∧
      (∀ (R : ℝ), 1 ≤ R → ∀ (v vin : Vec3) (fVal : ℝ),
        let ε_R : ℝ := (2 * R)⁻¹
        norm3 (v - vin) ≤ D_T →
        0 ≤ fVal →
        fVal ≤ (1 + ε_R) ^ datum.k * datum.C0 * (japaneseBracket vin) ^ (-datum.k) →
        fVal ≤ (1 + ε_R) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) ∧
        (1 + ε_R) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) ≤
          (2 : ℝ) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k)) ∧
      (∀ (m γ R : ℝ), 0 < m → 0 < γ → 1 ≤ R → ∀ (v vin : Vec3),
        let ε_R : ℝ := (2 * R)⁻¹
        norm3 (v - vin) ≤ D_T →
        Real.exp (γ * qRel m v) * Real.exp (γ * ε_R) ≤
          Real.exp (γ * (ε_R + D_T)) * Real.exp (γ * qRel m vin) ∧
        Real.exp (γ * (ε_R + D_T)) * Real.exp (γ * qRel m vin) ≤
          Real.exp (γ * (1 + D_T)) * Real.exp (γ * qRel m vin)) := by
    intro T hT Nmax D_T
    have hDpos : 0 < D_T := by dsimp [D_T]; positivity
    refine ⟨hDpos, ?_, ?_, ?_⟩
    · intro R hR
      have hnorm_le : data.dispNorm T R ≤ (2 : ℝ) ^ (Nmax + 1) := by
        by_contra hgt
        push Not at hgt
        have hlt_n0 : data.n0 T < Nmax + 1 := by
          have hle : data.n0 T ≤ Nmax := le_max_left _ _
          omega
        obtain ⟨ts, hts0, htsN, hstep⟩ :=
          data.hThresholdHit T R hT hR (Nmax + 1) hlt_n0 (le_of_lt hgt)
        have hdiv := (harmonic_doubling_divergence (le_of_lt hlt_n0) (data.hc0 T hT)
          ts hts0 htsN hstep).2
        have hfloor_lt : ((data.n0 T : ℝ) + 2) * Real.exp (T / data.c0 T) - 2 <
            (Nat.floor (((data.n0 T : ℝ) + 2) * Real.exp (T / data.c0 T) - 2) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hfloor_le : (Nat.floor (((data.n0 T : ℝ) + 2) * Real.exp (T / data.c0 T) - 2) : ℝ) ≤
            (Nmax : ℝ) :=
          Nat.cast_le.mpr (le_max_right (data.n0 T) _)
        have hcast : ((Nmax + 1 : ℕ) : ℝ) = (Nmax : ℝ) + 1 := by push_cast; ring
        linarith
      calc data.dispPhys T R ≤ ctx.mMax * data.dispNorm T R := data.hDispScale T R hT hR
        _ ≤ D_T := mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hmMax_pos)
    · intro R hR v vin fVal ε_R hdisp _hf0 hf_le
      have hε0 : 0 ≤ ε_R := by dsimp [ε_R]; positivity
      have hε1 : ε_R ≤ 1 / 2 := by
        dsimp [ε_R]
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hv_eq : v = vin + (v - vin) := by ext i; simp
      have hlip := qRel_lipschitz one_pos vin (v - vin)
      rw [← hv_eq] at hlip
      have hbr_le : japaneseBracket v ≤ (1 + D_T) * japaneseBracket vin := by
        have h1 : japaneseBracket v ≤ japaneseBracket vin + D_T := by
          unfold japaneseBracket
          linarith [(abs_le.mp hlip).2]
        have hge1 : 1 ≤ japaneseBracket vin := japaneseBracket_ge_one vin
        nlinarith
      have hv_pos : 0 < japaneseBracket v := qRel_pos one_pos v
      have hvin_pos : 0 < japaneseBracket vin := qRel_pos one_pos vin
      have hk_pos : 0 < datum.k := by linarith [datum.hk]
      have hpow_le : (japaneseBracket v) ^ datum.k ≤
          (1 + D_T) ^ datum.k * (japaneseBracket vin) ^ datum.k := by
        have h := Real.rpow_le_rpow (le_of_lt hv_pos) hbr_le (le_of_lt hk_pos)
        rwa [Real.mul_rpow (by linarith) (le_of_lt hvin_pos)] at h
      have hinv_le : (japaneseBracket vin) ^ (-datum.k) ≤
          (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) := by
        rw [Real.rpow_neg (le_of_lt hvin_pos), Real.rpow_neg (le_of_lt hv_pos)]
        have hp1 : 0 < (japaneseBracket v) ^ datum.k := Real.rpow_pos_of_pos hv_pos datum.k
        have hp2 : 0 < (japaneseBracket vin) ^ datum.k := Real.rpow_pos_of_pos hvin_pos datum.k
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp2 hp1]
        linarith
      have hpre_nn : 0 ≤ (1 + ε_R) ^ datum.k * datum.C0 :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (le_of_lt datum.hC0)
      have hpart1 : fVal ≤
          (1 + ε_R) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) := by
        have hmul := mul_le_mul_of_nonneg_left hinv_le hpre_nn
        linarith
      have hpart2 :
          (1 + ε_R) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) ≤
          (2 : ℝ) ^ datum.k * datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) := by
        have hpow2 : (1 + ε_R) ^ datum.k ≤ (2 : ℝ) ^ datum.k :=
          Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hk_pos)
        have hfac_nn : 0 ≤ datum.C0 * (1 + D_T) ^ datum.k * (japaneseBracket v) ^ (-datum.k) :=
          mul_nonneg (mul_nonneg (le_of_lt datum.hC0) (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg (le_of_lt hv_pos) _)
        have hmul := mul_le_mul_of_nonneg_right hpow2 hfac_nn
        linarith
      exact ⟨hpart1, hpart2⟩
    · intro m γ R hm hγ hR v vin ε_R hdisp
      have hv_eq : v = vin + (v - vin) := by ext i; simp
      have hlip := qRel_lipschitz hm vin (v - vin)
      rw [← hv_eq] at hlip
      have hq_le : qRel m v ≤ qRel m vin + D_T := by
        linarith [(abs_le.mp hlip).2]
      have hpart1 : Real.exp (γ * qRel m v) * Real.exp (γ * ε_R) ≤
          Real.exp (γ * (ε_R + D_T)) * Real.exp (γ * qRel m vin) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hε1 : ε_R ≤ 1 := by
        dsimp [ε_R]
        rw [inv_eq_one_div, div_le_one (by linarith)]
        linarith
      have hpart2 : Real.exp (γ * (ε_R + D_T)) * Real.exp (γ * qRel m vin) ≤
          Real.exp (γ * (1 + D_T)) * Real.exp (γ * qRel m vin) :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ)))
          (le_of_lt (Real.exp_pos _))
      exact ⟨hpart1, hpart2⟩
  have h2 : ∀ (γ : ℝ),
      Filter.Tendsto (fun R : ℝ => (1 + (2 * R)⁻¹) ^ datum.k) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun R : ℝ => Real.exp (γ * (2 * R)⁻¹)) Filter.atTop (nhds 1) :=
    fun γ => mollifier_factors_tendsto_one datum.k γ
  have h3 : Summable (fun j : ℕ =>
      ((2 : ℝ) ^ j * ctx.mMax) ^ (3 - datum.k) *
        Real.sqrt (Real.log (2 + (2 : ℝ) ^ j * ctx.mMax))) :=
    fourier_duhamel_shell_summable_kgt3 datum.hk hmMax_pos
  have h4 : ∀ (T : ℝ), 0 ≤ T → ∀ t ∈ Set.Icc 0 T,
      data.energyTraj t ≤ datum.H0 * Real.exp (lambdaExt ctx T * t) := by
    intro T hT
    have hΛ_nn : 0 ≤ lambdaExt ctx T := by
      unfold lambdaExt
      exact mul_nonneg (div_nonneg ctx.heMaxNonneg (le_of_lt ctx.hmMinPos)) (ctx.heExtNonneg T hT)
    exact energy_gronwall_ode hT hΛ_nn data.energyTraj data.hEnergyInit
      (data.hEnergyDiff T hT)
      (fun t ht => le_trans (le_abs_self _) (data.hEnergyBalance T hT t ht))
  have h5 : ctx.zeroExternalElectric → ∀ (T : ℝ), 0 ≤ T → ∀ t ∈ Set.Icc 0 T,
      data.energyTraj t = datum.H0 := by
    intro hzero T hT
    have hΛ0 : lambdaExt ctx T = 0 := by
      unfold lambdaExt
      rw [ctx.hZeroExternalElectric hzero T hT, mul_zero]
    exact energy_conservation_zero_deriv hT data.energyTraj data.hEnergyInit
      (data.hEnergyDiff T hT)
      (fun t ht => by
        have hb := data.hEnergyBalance T hT t ht
        rw [hΛ0, zero_mul] at hb
        exact abs_nonpos_iff.mp hb)
  exact ⟨h1, h2, h3, h4, h5⟩

end RVMUnbounded

end

end
