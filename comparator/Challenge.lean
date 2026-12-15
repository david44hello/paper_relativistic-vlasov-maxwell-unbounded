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

/-!
# Frozen Statement Challenge for `RVMUnbounded`

Exact theorem statements (`theorem ... := by sorry`) for all 10 headline targets
checked by Lake Comparator (`comparator.json`) for
*3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.

- **Targets 1–4 and 6–9** are 100% unconditional Lean 4 + Mathlib theorems proving the
  paper's standalone kinematic, 3D vector-algebraic, geometric (Ball-Exit Lemma in `ℝ³`),
  dyadic-exponent, summability, integrability, and differentiable scalar ODE estimates.
- **Targets 5 and 10** prove the paper's substantive `R`-uniform quantitative reductions
  (deriving an `R`-independent physical displacement ceiling from per-horizon doubling-time
  gaps, propagating pointwise polynomial and exponential bounds under `|v - v_in| ≤ D(T)`,
  deriving `R`-uniform `C¹` gradient ceilings from the two cases of Eq. (6.20), proving
  finite-horizon `T < L` shrinking-cone scalar stability/uniqueness, and establishing the
  `k ≤ 3` vs. `k = 4` / `3 < k < 4` integrability/summability contrast) over the quantitative
  records `DisplacementAndEnergyData` and `GradientBudgetAndConeData` whose mechanical joint
  sample inhabitance is verified in `RVMUnbounded/ConsistencyWitnesses.lean`.
-/

@[expose] public section

namespace RVMUnbounded

open scoped BigOperators

/-! ### Target 1 — Relativistic Kinematics, Poynting Algebra, Scalar Energy ODE, and Initial-Cone Integral (Unconditional) -/

/-- **Target 1 (Section 1.1, Eq. (2.3), Lemma 2.3, Mass Normalization (2.15), and Lemma 2.6 — Unconditional):**
1. Exact relativistic velocity-energy identities: `1 - |u_α(v)|² = m² / q_α(v)²`, `|u_α(v)| < 1`, `m ≤ q_α(v)`;
2. Exact light-cone deficit identity and lower bound: `2 d_α = |n - u_α|² + m² / q_α²` and `d_α ≥ m² / (2 q_α²)`;
3. Exact mass-normalization invariance: `q_m(m v̂) = m q₁(v̂)` and `u_m(m v̂) = u₁(v̂)`;
4. Exact 3D Poynting–kinetic flux identity `|E|² + |B|² - 2 n · (E × B) = |E + n × B|² + (n · B)²`,
   pointwise bound `|E × B| ≤ (|E|² + |B|²)/2`, and `G² ≤ 2 (|E + n × B|² + (n · B)²)`;
5. Scalar energy Grönwall ODE `E(t) ≤ E₀ exp(Λ t)` and exact conservation `E(t) = E₀` when `E' = 0`;
6. Initial-cone kernel identity `D k₀ = D(u₀ - n₀) + (a · (u₀ - n₀)) n₀`, bound `|D k₀| / d₀ ≤ 3√2 / √d₀`,
   and exact 1D polar integral `∫_{-1}^1 (1 - r s)^{-1/2} ds = 4 / (√(1+r) + √(1-r)) ≤ 4` for `0 ≤ r < 1`. -/
theorem target1_kinematics_poynting_and_energy :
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
      (∫ s in (-1 : ℝ)..1, (1 - r * s) ^ (-(1 : ℝ) / 2)) ≤ 4) := by
  sorry

/-! ### Target 2 — Signed-Cancellation Kinematic Identities, Mollifier Weight Bounds, and Background Shift (Unconditional) -/

/-- **Target 2 (Lemma 2.1, Lemma 2.2, and Proposition 2.4 — Unconditional):**
1. Proposition 2.4 exact unit-mass 3D kinematic identities underlying Eq. (2.18);
2. Lemma 2.2: exact 1-Lipschitzness of `q_α`, mollifier weight propagation
   `⟨v⟩ ≤ ⟨v - w⟩ + ε ≤ (1 + ε) ⟨v - w⟩`, polynomial tail factor `(1 + ε)^k ≤ 2^k`,
   and sharp limits `(1 + (2R)⁻¹)^k → 1` and `exp(γ (2R)⁻¹) → 1` as `R → ∞`;
3. Lemma 2.1: exact background-charge shift identity `(E - E_bg) + (E_ext + E_bg) = E + E_ext`
   and scalar triangle-inequality splitting skeleton for Eq. (2.2). -/
theorem target2_signed_cancellation_and_mollifier_weights :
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
      |loc + far| ≤ 2 * g_inf + C_far * g_l1) := by
  sorry

/-! ### Target 3 — Unconditional Tail-Suppression Exponents (`k > 2`), Polar-Cap Lumping, and External Magnetic Balance (Unconditional) -/

/-- **Target 3 (Section 3, Lemma 3.1, Lemma 4.1, Proposition 4.4 transition, and Appendix A.1 — Unconditional):**
1. Tail initial-momentum floor `q(v_in) ≥ p / 256` for `p > P ≥ 1024 (1 + D)` (Eq. (3.5));
2. All 8 dyadic tail-suppression exponents of Lemma 3.1 are positive and bounded below by
   `δ(k) = (k - 2) / 2 > 0` for every `k > 2`;
3. Exact dyadic tail sum `∑_{j=0}^∞ (2^{j+1} P)^{-δ} = P^{-δ} / (2^δ - 1)` for `P ≥ 1, δ > 0`;
4. Pointwise near/far `h`-balancing inequality `min(a h^α, b h^{-β}) ≤ a^{β/(α+β)} b^{α/(α+β)}`;
5. Polar-Cap Lumping Lemma 4.1(1) empty small sector (`θ > κ φ` on `φ < (1/4)/P`, `p ≤ P`, `κ ≤ 1/4`)
   and Proposition 4.4 bulk/tail scalar absorption `I P^{3 - k} ≤ P √I` (`k > 3`);
6. Appendix A.1 bulk external magnetic scalar absorption `I P^{2/3} ≤ P √I`. -/
theorem target3_tail_suppression_and_polar_cap :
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
      I * P ^ ((2 : ℝ) / 3) ≤ P * Real.sqrt I) := by
  sorry

/-! ### Target 4 — Bootstrap Strict-Improvement, Geometric Ball-Exit Lemma, and Harmonic Doubling Divergence (Unconditional) -/

/-- **Target 4 (Theorem 5.1 Steps 1–2 — Unconditional):**
1. Exact bootstrap strict-improvement constants `η = 1/256`, `M = max(32, 8 C_η)`,
   `A = max(1, 16 C_η M, 256 C_η²)` shrinking the signed-impulse estimate to `≤ (1/4) B`;
2. Small-`w` interval-length dichotomy: `M P √I + A I S < 32 w` with `M ≥ 32` implies `I ≤ (w / P)²`;
3. **Geometric Ball-Exit Lemma in `ℝ³`**: any continuous curve `γ : [s, t] → ℝ³` with
   `|γ(t) - γ(s)| ≥ (7/8) 2^{n-1}` (`n ≥ 5`) contains a subinterval `[a, b] ⊆ [s, t]` with
   `|γ(b) - γ(a)| ≥ 2^{n-3}` and `|γ(ζ)| ≥ 2^{n-4}` throughout `[a, b]`;
4. Explicit doubling-time step lower bound (Eq. (5.2)) and harmonic telescoping divergence
   `T₀ ≥ c₀ log((N + 2)/(n₀ + 2))`, giving `N ≤ (n₀ + 2) exp(T₀ / c₀) - 2`. -/
theorem target4_ball_exit_and_bootstrap_closure :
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
      (N : ℝ) ≤ ((n0 : ℝ) + 2) * Real.exp (T0 / c0) - 2) := by
  sorry

/-! ### Target 5 — Quantitative `R`-Uniform Displacement Ceiling, Tail Propagation, `H¹` Shell Summability, and External-Field Energy Closure -/

/-- **Target 5 (Quantitative Reductions for Theorems 5.1, 1.2, 1.4, and Proposition 7.2):**
Given any multispecies external-field context `ctx`, any `k`-admissible datum (`k > 3`),
and any `DisplacementAndEnergyData ctx datum` (supplying per-horizon `R`-independent
doubling-time gap sequences and the scalar original-variable energy balance — with NO
pre-supplied displacement ceiling and NO free `Prop` fields):
1. **Derives** the `R`-independent physical displacement ceiling
   `D(T) := m_max * 2^{max(n₀(T), ⌊(n₀(T) + 2) exp(T / c₀(T)) - 2⌋₊) + 1}` strictly from
   the threshold-crossing doubling-time hypothesis (`∀ R ≥ 1, dispPhys T R ≤ D(T)`);
2. **Propagates pointwise polynomial tails** along any displacement `|v - v_in| ≤ D(T)`:
   if `0 ≤ fVal ≤ (1 + ε_R)^k C₀ ⟨v_in⟩^{-k}`, then
   `fVal ≤ (1 + ε_R)^k C₀ (1 + D(T))^k ⟨v⟩^{-k} ≤ 2^k C₀ (1 + D(T))^k ⟨v⟩^{-k}`;
3. **Propagates exponential weights** along any displacement `|v - v_in| ≤ D(T)` (`m > 0`, `γ > 0`):
   `exp(γ q_m(v)) * exp(γ ε_R) ≤ exp(γ (ε_R + D(T))) * exp(γ q_m(v_in)) ≤ exp(γ (1 + D(T))) * exp(γ q_m(v_in))`,
   with sharp limits `(1 + ε_R)^k → 1` and `exp(γ ε_R) → 1` as `R → ∞`;
4. Unconditional `k > 3` Fourier–Duhamel dyadic shell summability of `P_j^{3 - k} √log(2 + P_j)`;
5. Scalar original-variable energy Grönwall `H(t) ≤ H₀ exp(Λ_ext(T) t)` and exact conservation
   `H(t) = H₀` whenever `E_ext ≡ 0`. -/
theorem target5_thm12_and_thm14_global_k_gt_3_and_external_fields :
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
  sorry

/-! ### Target 6 — Momentum-Scale Characteristic Jacobian Damping `√(M/P)` (Lemma 6.2 — Unconditional) -/

/-- **Target 6 (Lemma 6.2 — Unconditional):**
1. Formula action bound `|velDerivApply m v w| ≤ |w| / q_α(v)`;
2. High-momentum floor preservation along any subarc displacement `|V - v| ≤ 2 D`:
   `q_α(v) ≥ 4 (m_max + 1 + D)` implies `q_α(V) ≥ q_α(v) / 2`;
3. Lemma 6.2(1) low bounded momenta ODE Grönwall bound for differentiable nonnegative scalar majorants `Z_X, Z_V`;
4. Lemma 6.2(2) intermediate momenta weighted Grönwall bound with `γ = √(M / P)` and `Q_P = γ Z_X + P⁻¹ Z_V`;
5. Lemma 6.2(3) high-momentum (`P ≥ M / 2`) `O(1)` spatial majorant `Z_X ≤ E₀`, `Z_V ≤ C_J M` (when `Z_X(0)=1, Z_V(0)=0`)
   and `Z_V ≤ E₀`, `Z_X ≤ C_J / P` (when `Z_X(0)=0, Z_V(0)=1`, Eqs. (6.10)–(6.11)). -/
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
  sorry

/-! ### Target 7 — Dynamic Dyadic Shell Sums, Linear Grönwall (`k > 4`), Osgood–Grönwall (`k = 4`), and Scalar `C^m` Grönwall (Unconditional) -/

/-- **Target 7 (Theorems 6.3 and 6.4 — Unconditional):**
1. Dynamic shell sum uniform convergence for `k > 4`: `∑_{j=1}^J (2^j P₀)^{4 - k} ≤ P₀^{4 - k} / (2^{k-4} - 1)`;
2. Endpoint `k = 4` shell count bound `∑_{j=1}^J 1 = J ≤ log(2 + M) / log 2` for `2^J P₀ ≤ M`;
3. Weighted `√(M / P_j)` shell sum for all `k ≥ 4`: `∑_{j=1}^J √(M / P_j) P_j^{4 - k} ≤ √M P₀^{-1/2} / (√2 - 1)`;
4. Linear Grönwall closure (`k > 4`): `M(0) = 2`, `M' ≤ C M` implies `M(t) ≤ 2 exp(C t)`;
5. **Osgood–Grönwall closure (`k = 4`)**: `M(0) = 2`, `M ≥ 2`, `M' ≤ C M log(2 + M)` implies
   `M(t) ≤ 4^{exp(C t)}` (Eq. (6.20));
6. Theorem 6.4 scalar linear integral-Grönwall closure: `G(t) ≤ C_m (1 + I_G(t))` implies `G(t) ≤ C_m exp(C_m t)`. -/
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
  sorry

/-! ### Target 8 — Transverse Mode Algebra, Multiplier Bound, and `k > 3` Dyadic Shell Summability (Theorem 7.1 — Unconditional) -/

/-- **Target 8 (Theorem 7.1 Step 2 — Unconditional):**
1. Exact real-component transverse Maxwell mode identity `|Z_+|² + |Z_-|² = 2 (|Π_n E|² + |Π_n B|²)`,
   orthogonal decomposition `|E|² = |Π_n E|² + (n · E)²`, and `|n × B|² = |Π_n B|²`;
2. Pointwise algebraic bounds on the transverse Fourier–Duhamel multiplier `a_{σ,α}(n, v)`:
   `d_σ ≥ m² / (2 q²)`, `|Π_n u_α|² ≤ 2 d_σ`, and `|a_{σ,α}| ≤ √2 / √d_σ` for `σ ∈ {+1, -1}` (Eq. (7.6));
3. Exact scalar shell product `(P^{3/2} √log(2+P)) P^{3/2 - k} = P^{3 - k} √log(2+P)`
   and unconditional dyadic shell summability for every `k > 3` and `m_max > 0`. -/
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
  sorry

/-! ### Target 9 — Shrinking-Cone Weighted `L²` Exponents/Flux/ODE and Non-Vacuity Integrability/Summability (Unconditional) -/

/-- **Target 9 (Theorem 7.3 and Proposition A.1, Appendix A.2 — Unconditional):**
1. Shrinking-cone weighted `L²` exponent verification for `σ = min(k, k₂)/2` (`k, k₂ > 3`):
   `σ > 3/2`, `2σ > 3`, `2k - 2σ > 3`, `2k₂ - 2σ > 3`;
2. Boundary flux non-positivity on `∂ B_{L - t}`: `|e|² + |b|² + 2 (e × b) · n ≥ 0` and `1 + u_α · n > 0`;
3. Scalar Grönwall stability `H(t) ≤ exp(Λ t) H(0)` and uniqueness (`H(0) = 0 → H(t) = 0`);
4. Non-vacuity at `k = 4` (Proposition A.1(2), Eq. (A.1)): radial kinetic-energy integrability
   `∫_0^∞ r² / ((1 + r²)^{3/2} (log(2 + √(1 + r²)))³) dr < ∞` and all-order log absorption
   `q^{-4} (log(2 + q))^m ≤ C q^{-(4 - ε)}` (`ε > 0`);
5. Non-vacuity across `3 < k < 4` (Proposition A.1(3), Eq. (A.2)): `β₀ = (5 - k)/4 ∈ (1/4, 1/2)`,
   `1 - β₀ > 1/2`, finite kinetic-energy & charge-density shell summability, and pairwise disjoint
   dyadic shells `(2^n, 2^{n+1})`;
6. Sharp `k ≤ 3` divergence contrast (Proposition A.1(1)): `r ↦ r² (1 + r)^{-k}` is non-integrable
   on `[1, ∞)` for every `k ≤ 3`. -/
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
  sorry

/-! ### Target 10 — Quantitative `R`-Uniform `C¹` Gradient Bounds (`k ≥ 4`), Finite-Horizon Cone Uniqueness, and Sharp `k = 3` Analytic Contrast -/

/-- **Target 10 (Quantitative Reductions for Theorems 1.1, 1.3, 6.3, 7.3, and Proposition A.1):**
Given any multispecies external-field context `ctx`, any `k`-admissible datum with `k ≥ 4`,
and any `GradientBudgetAndConeData ctx datum` (with `R`-indexed `gradBudget R t`, common
`R`-independent `shellConst T`, and finite-horizon `T < L` cone energy `coneDiffEnergy L t` —
zero free `Prop` fields):
1. **Derives** `R`-uniform finite-horizon `C¹` gradient bounds on every `[0, T]`:
   - for `k > 4`: `∀ R ≥ 1, ∀ t ∈ [0, T], M^{(R)}(t) ≤ 2 exp(C(T) t)`;
   - for `k = 4`: `∀ R ≥ 1, ∀ t ∈ [0, T], M^{(R)}(t) ≤ 4^{exp(C(T) t)}`;
   - uniformly for all `k ≥ 4`: `∃ B, ∀ R ≥ 1, ∀ t ∈ [0, T], M^{(R)}(t) ≤ B`;
2. **Derives** finite-horizon (`0 ≤ T < L`) shrinking-cone weighted `L²` stability
   `H_L(t) ≤ exp(Λ(T) t) H_L(0)` and uniqueness (`H_L(0) = 0 → H_L(t) = 0`) on `[0, T]`;
3. **Establishes** the unconditional sharp `k = 3` analytic contrast: non-integrability of
   `r² (1 + r)^{-k}` on `[1, ∞)` for every `k ≤ 3`, contrasted with radial kinetic-energy
   integrability at `k = 4` (Eq. (A.1)) and angular-beam kinetic-energy shell summability
   across `3 < k < 4` (Eq. (A.2)). -/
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
  sorry

end RVMUnbounded

end
