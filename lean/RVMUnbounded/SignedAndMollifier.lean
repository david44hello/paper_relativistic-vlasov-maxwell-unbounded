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
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Target 2: Signed-Cancellation Invariance, Mollifier Weight Bounds, and Background Reduction

Proofs of selected unconditional 3D kinematic identities, weight-propagation inequalities,
and scalar splitting estimates used in Lemma 2.1, Lemma 2.2 (Eq. (2.7)), and
Proposition 2.4 (Eq. (2.18)).
-/

@[expose] public section

noncomputable section

namespace RVMUnbounded

/-! ### Proposition 2.4: Multispecies Signed-Cancellation Kinematic Identities -/

theorem signed_cancellation_identities (n u a : Vec3) {q qX : ℝ}
    (_hn : IsUnitVec3 n) (hq : 0 < q) (hqX : 0 < qX)
    (hu : normSq3 u = 1 - q⁻¹ ^ 2) (ha : normSq3 a = 1 - qX⁻¹ ^ 2) :
    let d := 1 - dot3 n u
    let D := 1 - dot3 n a
    let e := 1 - dot3 a u
    let k0 := u - (e / D) • n
    let r' := d / D - 1
    let N0 := (d / D) • (a - n) + (n - u)
    0 < d → 0 < D →
    dot3 N0 u - d * r' - q⁻¹ ^ 2 = -(e * d) / D ∧
    N0 + ((dot3 N0 a) / D) • n + k0 = (d / D) • (a - (1 / (qX ^ 2 * D)) • n) := by
  intro d D e k0 r' N0 _hd hD
  have hDne : D ≠ 0 := ne_of_gt hD
  have hqne : q ≠ 0 := ne_of_gt hq
  have hqXne : qX ≠ 0 := ne_of_gt hqX
  have hdot_N0_u : dot3 N0 u = (d / D) * (dot3 a u - dot3 n u) + (dot3 n u - normSq3 u) := by
    dsimp [N0]; unfold normSq3 dot3; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hdot_N0_a : dot3 N0 a = (d / D) * (normSq3 a - dot3 n a) + (dot3 n a - dot3 a u) := by
    dsimp [N0]; unfold normSq3 dot3; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hid1 : dot3 N0 u - d * r' - q⁻¹ ^ 2 = -(e * d) / D := by
    rw [hdot_N0_u, hu]
    dsimp [d, D, e, r'] at hDne ⊢
    field_simp [hDne, hqne]
    ring
  have hid2 : N0 + ((dot3 N0 a) / D) • n + k0 = (d / D) • (a - (1 / (qX ^ 2 * D)) • n) := by
    have hcoeff : dot3 N0 a / D = d / D - d / (qX ^ 2 * D ^ 2) - 1 + e / D := by
      rw [hdot_N0_a, ha]
      dsimp [d, D, e] at hDne ⊢
      field_simp [hDne, hqXne]
      ring
    ext i
    change N0 i + (dot3 N0 a / D) * n i + k0 i = (d / D) * (a i - 1 / (qX ^ 2 * D) * n i)
    rw [hcoeff]
    change ((d / D) * (a i - n i) + (n i - u i)) +
      (d / D - d / (qX ^ 2 * D ^ 2) - 1 + e / D) * n i +
      (u i - (e / D) * n i) = (d / D) * (a i - 1 / (qX ^ 2 * D) * n i)
    field_simp [hDne, hqXne]
    ring
  exact ⟨hid1, hid2⟩

/-! ### Lemma 2.2: 1-Lipschitzness of `qRel` and Mollifier Weight Propagation -/

theorem qRel_lipschitz {m : ℝ} (hm : 0 < m) (v w : Vec3) :
    |qRel m (v + w) - qRel m v| ≤ norm3 w := by
  have hq1 : 0 < qRel m (v + w) := qRel_pos hm (v + w)
  have hq2 : 0 < qRel m v := qRel_pos hm v
  have hle1 : qRel m (v + w) ≤ qRel m v + norm3 w := by
    have hsq : (qRel m (v + w)) ^ 2 ≤ (qRel m v + norm3 w) ^ 2 := by
      rw [qRel_sq hm (v + w), add_sq, qRel_sq hm v, norm3_sq]
      have hexp : normSq3 (v + w) = normSq3 v + 2 * dot3 v w + normSq3 w := by
        unfold normSq3 dot3; simp [Pi.add_apply]; ring
      rw [hexp]
      have hdot : dot3 v w ≤ norm3 v * norm3 w := dot3_le_mul_norm3 v w
      have hv_le_q : norm3 v ≤ qRel m v := by
        have h : normSq3 v ≤ m ^ 2 + normSq3 v := by linarith [sq_nonneg m]
        unfold norm3 qRel; exact Real.sqrt_le_sqrt h
      nlinarith [norm3_nonneg w]
    nlinarith [norm3_nonneg w]
  have hle2 : qRel m v ≤ qRel m (v + w) + norm3 w := by
    have hsq : (qRel m v) ^ 2 ≤ (qRel m (v + w) + norm3 w) ^ 2 := by
      rw [qRel_sq hm v, add_sq, qRel_sq hm (v + w), norm3_sq]
      have hexp : normSq3 v = normSq3 (v + w) - 2 * dot3 (v + w) w + normSq3 w := by
        unfold normSq3 dot3; simp [Pi.add_apply]; ring
      rw [hexp]
      have hdot : -dot3 (v + w) w ≤ norm3 (v + w) * norm3 w := by
        have habs := abs_dot3_le_mul_norm3 (v + w) w
        linarith [(abs_le.mp habs).1]
      have hvw_le_q : norm3 (v + w) ≤ qRel m (v + w) := by
        have h : normSq3 (v + w) ≤ m ^ 2 + normSq3 (v + w) := by linarith [sq_nonneg m]
        unfold norm3 qRel; exact Real.sqrt_le_sqrt h
      nlinarith [norm3_nonneg w]
    nlinarith [norm3_nonneg w]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem japaneseBracket_ge_one (v : Vec3) : 1 ≤ japaneseBracket v :=
  qRel_ge_mass one_pos v

theorem japaneseBracket_mollifier_bound {ε : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1 / 2)
    (v w : Vec3) (hw : norm3 w ≤ ε) :
    japaneseBracket v ≤ japaneseBracket (v - w) + ε ∧
    japaneseBracket v ≤ (1 + ε) * japaneseBracket (v - w) := by
  have hsub : v = (v - w) + w := by ext i; simp
  have hlip := qRel_lipschitz one_pos (v - w) w
  rw [← hsub] at hlip
  have h1 : japaneseBracket v ≤ japaneseBracket (v - w) + ε := by
    unfold japaneseBracket
    linarith [(abs_le.mp hlip).2]
  have h2 : japaneseBracket v ≤ (1 + ε) * japaneseBracket (v - w) := by
    have hge1 := japaneseBracket_ge_one (v - w)
    nlinarith
  exact ⟨h1, h2⟩

theorem mollifier_tail_factor_bound {k ε C0 : ℝ} (hk : 0 < k) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hC0 : 0 ≤ C0) (v w : Vec3) (hw : norm3 w ≤ ε) :
    C0 * (japaneseBracket (v - w)) ^ (-k) ≤ (1 + ε) ^ k * C0 * (japaneseBracket v) ^ (-k) ∧
    (1 + ε) ^ k * C0 * (japaneseBracket v) ^ (-k) ≤ (2 : ℝ) ^ k * C0 * (japaneseBracket v) ^ (-k) := by
  have hbr := (japaneseBracket_mollifier_bound hε0 hε1 v w hw).2
  have hv_pos : 0 < japaneseBracket v := qRel_pos one_pos v
  have hvw_pos : 0 < japaneseBracket (v - w) := qRel_pos one_pos (v - w)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hpow_le : (japaneseBracket v) ^ k ≤ ((1 + ε) * japaneseBracket (v - w)) ^ k :=
    Real.rpow_le_rpow (le_of_lt hv_pos) hbr (le_of_lt hk)
  rw [Real.mul_rpow (le_of_lt h1ε_pos) (le_of_lt hvw_pos)] at hpow_le
  have hinv_le : (japaneseBracket (v - w)) ^ (-k) ≤ (1 + ε) ^ k * (japaneseBracket v) ^ (-k) := by
    rw [Real.rpow_neg (le_of_lt hvw_pos), Real.rpow_neg (le_of_lt hv_pos)]
    have hp1 : 0 < (japaneseBracket v) ^ k := Real.rpow_pos_of_pos hv_pos k
    have hp2 : 0 < (japaneseBracket (v - w)) ^ k := Real.rpow_pos_of_pos hvw_pos k
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp2 hp1]
    linarith
  have hpart1 : C0 * (japaneseBracket (v - w)) ^ (-k) ≤ (1 + ε) ^ k * C0 * (japaneseBracket v) ^ (-k) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hC0
    linarith
  have hpart2 : (1 + ε) ^ k * C0 * (japaneseBracket v) ^ (-k) ≤
      (2 : ℝ) ^ k * C0 * (japaneseBracket v) ^ (-k) := by
    have h2 : (1 + ε) ^ k ≤ (2 : ℝ) ^ k :=
      Real.rpow_le_rpow (le_of_lt h1ε_pos) (by linarith) (le_of_lt hk)
    have hnn : 0 ≤ C0 * (japaneseBracket v) ^ (-k) :=
      mul_nonneg hC0 (Real.rpow_nonneg (le_of_lt hv_pos) _)
    nlinarith
  exact ⟨hpart1, hpart2⟩

theorem mollifier_factors_tendsto_one (k γ : ℝ) :
    Filter.Tendsto (fun R : ℝ => (1 + (2 * R)⁻¹) ^ k) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun R : ℝ => Real.exp (γ * (2 * R)⁻¹)) Filter.atTop (nhds 1) := by
  have h2R : Filter.Tendsto (fun R : ℝ => 2 * R) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
  have hinv : Filter.Tendsto (fun R : ℝ => (2 * R)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h2R
  have h1 : Filter.Tendsto (fun R : ℝ => (1 + (2 * R)⁻¹) ^ k) Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun R : ℝ => 1 + (2 * R)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hrpow : Filter.Tendsto (fun R : ℝ => (1 + (2 * R)⁻¹) ^ k) Filter.atTop (nhds ((1 : ℝ) ^ k)) :=
      hbase.rpow_const (Or.inl one_ne_zero)
    simpa using hrpow
  have h2 : Filter.Tendsto (fun R : ℝ => Real.exp (γ * (2 * R)⁻¹)) Filter.atTop (nhds 1) := by
    have harg : Filter.Tendsto (fun R : ℝ => γ * (2 * R)⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hinv
    have hexp : Filter.Tendsto (fun R : ℝ => Real.exp (γ * (2 * R)⁻¹)) Filter.atTop (nhds (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp harg
    simpa using hexp
  exact ⟨h1, h2⟩

/-! ### Target 2 Assembly -/

public theorem target2_signed_cancellation_and_mollifier_weights :
    (∀ (n u a : Vec3) (q qX : ℝ),
      IsUnitVec3 n → 0 < q → 0 < qX →
      normSq3 u = 1 - q⁻¹ ^ 2 →
      normSq3 a = 1 - qX⁻¹ ^ 2 →
      let d := 1 - dot3 n u
      let D := 1 - dot3 n a
      let e := 1 - dot3 a u
      let k0 := u - (e / D) • n
      let r' := d / D - 1
      let N0 := (d / D) • (a - n) + (n - u)
      0 < d → 0 < D →
      dot3 N0 u - d * r' - q⁻¹ ^ 2 = -(e * d) / D ∧
      N0 + ((dot3 N0 a) / D) • n + k0 = (d / D) • (a - (1 / (qX ^ 2 * D)) • n)) ∧
    (∀ (m : ℝ), 0 < m → ∀ (v w : Vec3),
      |qRel m (v + w) - qRel m v| ≤ norm3 w) ∧
    (∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 2 → ∀ (v w : Vec3), norm3 w ≤ ε →
      japaneseBracket v ≤ japaneseBracket (v - w) + ε ∧
      japaneseBracket v ≤ (1 + ε) * japaneseBracket (v - w)) ∧
    (∀ (k ε C0 : ℝ), 0 < k → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ C0 →
      ∀ (v w : Vec3), norm3 w ≤ ε →
      C0 * (japaneseBracket (v - w)) ^ (-k) ≤ (1 + ε) ^ k * C0 * (japaneseBracket v) ^ (-k) ∧
      (1 + ε) ^ k * C0 * (japaneseBracket v) ^ (-k) ≤ (2 : ℝ) ^ k * C0 * (japaneseBracket v) ^ (-k)) ∧
    (∀ (k γ : ℝ),
      Filter.Tendsto (fun R : ℝ => (1 + (2 * R)⁻¹) ^ k) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun R : ℝ => Real.exp (γ * (2 * R)⁻¹)) Filter.atTop (nhds 1)) ∧
    (∀ (E E_ext E_bg : Vec3), (E - E_bg) + (E_ext + E_bg) = E + E_ext) ∧
    (∀ (g_inf g_l1 C_far loc far : ℝ),
      0 ≤ g_inf → 0 ≤ g_l1 → 0 ≤ C_far →
      |loc| ≤ 2 * g_inf → |far| ≤ C_far * g_l1 →
      |loc + far| ≤ 2 * g_inf + C_far * g_l1) :=
  ⟨fun n u a _ _ hn hq hqX hu ha => signed_cancellation_identities n u a hn hq hqX hu ha,
   fun _ hm v w => qRel_lipschitz hm v w,
   fun _ hε0 hε1 v w hw => japaneseBracket_mollifier_bound hε0 hε1 v w hw,
   fun _ _ _ hk hε0 hε1 hC0 v w hw => mollifier_tail_factor_bound hk hε0 hε1 hC0 v w hw,
   fun k γ => mollifier_factors_tendsto_one k γ,
   fun E E_ext E_bg => by ext i; simp,
   fun _ _ _ loc far _ _ _ h1 h2 => le_trans (abs_add_le loc far) (add_le_add h1 h2)⟩

end RVMUnbounded

end

end
