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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Core Definitions and Quantitative Interfaces for Unbounded-Momentum 3D RVM

Shared vocabulary, 3D relativistic kinematics, real-component electromagnetic algebra,
and quantitative ODE/doubling-time interfaces for
*3D Relativistic Thermal Plasmas Stay Smooth Forever Without Momentum Cutoffs*.

## Scope Discipline
- Targets 1–4 and 6–9 are standalone unconditional Lean 4 + Mathlib theorems proving
  the paper's kinematic, 3D algebraic, geometric (Ball-Exit Lemma in `ℝ³`), dyadic-exponent,
  summability, integrability, and differentiable scalar ODE (Grönwall and Osgood–Grönwall)
  estimates without extra interfaces.
- Targets 5 and 10 formalize the paper's quantitative `R`-uniform reductions:
  deriving a single `R`-independent physical displacement ceiling `D(T)` from per-horizon
  doubling-time gap sequences, propagating pointwise polynomial and exponential envelopes
  under `‖v - v_in‖ ≤ D(T)`, proving `k > 3` Fourier–Duhamel shell summability, deriving
  `R`-uniform `C¹` gradient ceilings from the two cases of Eq. (6.20), proving finite-horizon
  (`T < L`) shrinking-cone scalar stability/uniqueness, and verifying the `k ≤ 3` vs. `k = 4`
  / `3 < k < 4` integrability/summability threshold.
- PDE-level constructions (fixed-`R` smooth local existence, Glassey–Strauss integral
  representations, Fourier-transform/Aubin–Lions/Arzelà–Ascoli limit passage,
  DiPerna–Lions commutator renormalization, and the cited `k ≤ 3` non-continuation
  examples in the literature) remain in the paper and are outside the Lean formalization.
-/

namespace RVMUnbounded

@[expose] public section

noncomputable section

/-! ### 1. Three-Dimensional Vector Algebra and Relativistic Kinematics -/

/-- Three-dimensional Euclidean vector represented as `Fin 3 → ℝ`. -/
public abbrev Vec3 : Type := Fin 3 → ℝ

/-- Euclidean inner product on `Vec3`. -/
public def dot3 (x y : Vec3) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Squared Euclidean norm on `Vec3`. -/
public def normSq3 (x : Vec3) : ℝ :=
  dot3 x x

/-- Euclidean norm on `Vec3`. -/
public def norm3 (x : Vec3) : ℝ :=
  Real.sqrt (normSq3 x)

/-- Three-dimensional cross product on `Vec3`. -/
public def cross3 (x y : Vec3) : Vec3 :=
  ![x 1 * y 2 - x 2 * y 1,
    x 2 * y 0 - x 0 * y 2,
    x 0 * y 1 - x 1 * y 0]

/-- Unit-sphere predicate `|n|² = 1` on `Vec3`. -/
public def IsUnitVec3 (n : Vec3) : Prop :=
  normSq3 n = 1

/-- Relativistic particle energy `q_α(v) = √(m² + |v|²)`. -/
public def qRel (m : ℝ) (v : Vec3) : ℝ :=
  Real.sqrt (m ^ 2 + normSq3 v)

/-- Japanese bracket `⟨v⟩ = √(1 + |v|²) = q₁(v)`. -/
public def japaneseBracket (v : Vec3) : ℝ :=
  qRel 1 v

/-- Relativistic velocity `u_α(v) = v / q_α(v)`. -/
public def uRel (m : ℝ) (v : Vec3) : Vec3 :=
  (qRel m v)⁻¹ • v

/-- Directional light-cone deficit `d_α(n, v) = 1 - n · u_α(v)`. -/
public def deficit (m : ℝ) (n v : Vec3) : ℝ :=
  1 - dot3 n (uRel m v)

/-- Combined backward light-cone electromagnetic quantity `G = |E + n × B| + |n · B|`. -/
public def poyntingG (n E B : Vec3) : ℝ :=
  norm3 (E + cross3 n B) + |dot3 n B|

/-- Transverse orthogonal projection `Π_n w = w - (n · w) n`. -/
public def transverseProj (n w : Vec3) : Vec3 :=
  w - (dot3 n w) • n

/-- Real-component transverse Maxwell mode `Z_σ = Π_n E + σ (n × B)` (applied componentwise
to real and imaginary parts of Fourier modes). -/
public def maxwellMode (σ : ℝ) (n E B : Vec3) : Vec3 :=
  transverseProj n E + σ • cross3 n B

/-- Transverse Fourier–Duhamel multiplier `a_{σ,α}(n, v) = Π_n u_α(v) / (σ + n · u_α(v))`. -/
public def duhamelMultiplier (σ m : ℝ) (n v : Vec3) : Vec3 :=
  (σ + dot3 n (uRel m v))⁻¹ • transverseProj n (uRel m v)

/-- Explicit formula for the relativistic velocity Jacobian action
`q_α(v)⁻¹ (w - (u_α(v) · w) u_α(v))`. -/
public def velDerivApply (m : ℝ) (v w : Vec3) : Vec3 :=
  (qRel m v)⁻¹ • (w - (dot3 (uRel m v) w) • uRel m v)

/-! ### 2. Multispecies Plasma Parameters and External-Field Context -/

/-- Multispecies mass, charge, and finite-horizon external-field parameters
(Section 1.1 and Lemma 2.3). -/
public structure RVMExternalContext where
  /-- Number of particle species (`N ≥ 1`). -/
  numSpecies : ℕ
  /-- At least one species is present. -/
  hSpeciesPos : 1 ≤ numSpecies
  /-- Minimum species rest mass `m_min > 0`. -/
  mMin : ℝ
  /-- Maximum species rest mass `m_max ≥ m_min`. -/
  mMax : ℝ
  /-- Maximum absolute species charge `e_max ≥ 0`. -/
  eMax : ℝ
  /-- Positivity of `m_min`. -/
  hmMinPos : 0 < mMin
  /-- Mass ordering `m_min ≤ m_max`. -/
  hmOrder : mMin ≤ mMax
  /-- Nonnegativity of `e_max`. -/
  heMaxNonneg : 0 ≤ eMax
  /-- Finite-horizon `L^∞` bound on prescribed external electric field `E_ext`. -/
  eExtSup : ℝ → ℝ
  /-- Nonnegativity of `eExtSup`. -/
  heExtNonneg : ∀ T, 0 ≤ T → 0 ≤ eExtSup T
  /-- Whether `E_ext ≡ 0` (yielding exact original-variable energy conservation). -/
  zeroExternalElectric : Prop
  /-- When `E_ext ≡ 0`, its supremum norm vanishes. -/
  hZeroExternalElectric : zeroExternalElectric → ∀ T, 0 ≤ T → eExtSup T = 0

/-- External-field energy growth rate `Λ_ext(T) = (e_max / m_min) sup_{[0,T]} ‖E_ext‖_∞`. -/
public def lambdaExt (ctx : RVMExternalContext) (T : ℝ) : ℝ :=
  (ctx.eMax / ctx.mMin) * ctx.eExtSup T

/-- `k`-admissible initial datum parameters (`k > 3`, Section 1.3). -/
public structure AdmissibleDatum (ctx : RVMExternalContext) where
  /-- Polynomial momentum-tail decay exponent `k > 3`. -/
  k : ℝ
  /-- Integrable-tail condition `k > 3`. -/
  hk : 3 < k
  /-- Pointwise tail envelope constant `C₀ > 0`. -/
  C0 : ℝ
  /-- Positivity of `C₀`. -/
  hC0 : 0 < C0
  /-- Finite initial total energy `H₀ ≥ 0`. -/
  H0 : ℝ
  /-- Nonnegativity of `H₀`. -/
  hH0 : 0 ≤ H0
  /-- Regularity order `m` (`C^m`-admissibility). -/
  regOrder : ℕ
  /-- Common minimum derivative decay exponent `k̃_{m+1} > 3`. -/
  kTilde : ℝ
  /-- Integrability of derivative decay exponent. -/
  hkTilde : 3 < kTilde
  /-- Common minimum exponent is at most `k`. -/
  hkTildeLe : kTilde ≤ k

/-! ### 3. Quantitative Doubling-Time, Energy, Gradient-Budget, and Shrinking-Cone Records -/

/-- Quantitative record supplying the per-horizon, `R`-independent doubling-time gap
structure of Theorem 5.1 Step 2 and the scalar original-variable energy balance of
Lemma 2.3 / Proposition 7.2 (no pre-supplied displacement ceiling and no free `Prop` fields). -/
public structure DisplacementAndEnergyData (ctx : RVMExternalContext)
    (datum : AdmissibleDatum ctx) where
  /-- Horizon-dependent base dyadic scale `n₀(T) ≥ 5` independent of `R ≥ 1`. -/
  n0 : ℝ → ℕ
  /-- `n₀(T) ≥ 5` on every horizon `T ≥ 0`. -/
  hn0 : ∀ T, 0 ≤ T → 5 ≤ n0 T
  /-- Horizon-dependent doubling-time constant `c₀(T) > 0` independent of `R ≥ 1`. -/
  c0 : ℝ → ℝ
  /-- Positivity of `c₀(T)` on every horizon `T ≥ 0`. -/
  hc0 : ∀ T, 0 ≤ T → 0 < c0 T
  /-- Normalized maximal momentum displacement `D^{(R)}(T)` indexed by horizon `T` and truncation `R`. -/
  dispNorm : ℝ → ℝ → ℝ
  /-- Physical maximal momentum displacement indexed by horizon `T` and truncation `R`. -/
  dispPhys : ℝ → ℝ → ℝ
  /-- Mass-normalization conversion `dispPhys T R ≤ mMax * dispNorm T R`. -/
  hDispScale : ∀ T R, 0 ≤ T → 1 ≤ R → dispPhys T R ≤ ctx.mMax * dispNorm T R
  /-- Threshold-crossing doubling-time hypothesis (Theorem 5.1 Step 2):
  whenever `dispNorm T R ≥ 2^N` with `N > n₀(T)`, there exists a hitting-time sequence
  `ts : ℕ → ℝ` on `[0, T]` with gaps `ts n - ts (n - 1) ≥ c₀(T) / (n + 1)`. -/
  hThresholdHit : ∀ T R, 0 ≤ T → 1 ≤ R → ∀ N : ℕ, n0 T < N →
    (2 : ℝ) ^ N ≤ dispNorm T R →
    ∃ ts : ℕ → ℝ, 0 ≤ ts (n0 T) ∧ ts N ≤ T ∧
      ∀ n ∈ Finset.Ioc (n0 T) N, c0 T / ((n : ℝ) + 1) ≤ ts n - ts (n - 1)
  /-- Scalar total energy trajectory `H(t)` in original variables. -/
  energyTraj : ℝ → ℝ
  /-- Initial energy `H(0) = H₀`. -/
  hEnergyInit : energyTraj 0 = datum.H0
  /-- Differentiability of `H(t)` on every finite horizon `[0, T]`. -/
  hEnergyDiff : ∀ T, 0 ≤ T → ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ energyTraj t
  /-- Scalar original-variable energy differential inequality `|H'(t)| ≤ Λ_ext(T) H(t)`. -/
  hEnergyBalance : ∀ T, 0 ≤ T → ∀ t ∈ Set.Icc 0 T,
    |deriv energyTraj t| ≤ lambdaExt ctx T * energyTraj t

/-- Quantitative record supplying an `R`-indexed family of cumulative field-gradient budgets
`M^{(R)}(t)` obeying Eq. (6.20) with a common `R`-independent constant `C(T)`, together with
a finite-horizon (`T < L`) shrinking-cone weighted `L²` difference scalar `H_L(t)` obeying
the differential inequality of Theorem 7.3 (no free `Prop` fields). -/
public structure GradientBudgetAndConeData (ctx : RVMExternalContext)
    (datum : AdmissibleDatum ctx) where
  /-- `R`-indexed cumulative field-gradient budget `M^{(R)}(t)` for `R ≥ 1` and `t ≥ 0`. -/
  gradBudget : ℝ → ℝ → ℝ
  /-- Initial value `M^{(R)}(0) = 2` for every `R ≥ 1`. -/
  hGradInit : ∀ R, 1 ≤ R → gradBudget R 0 = 2
  /-- Lower bound `M^{(R)}(t) ≥ 2` for every `R ≥ 1` and `t ≥ 0`. -/
  hGradGeTwo : ∀ R, 1 ≤ R → ∀ t, 0 ≤ t → 2 ≤ gradBudget R t
  /-- Differentiability in `t` on every finite horizon `[0, T]` for every `R ≥ 1`. -/
  hGradDiff : ∀ R, 1 ≤ R → ∀ T, 0 ≤ T → ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (gradBudget R) t
  /-- Common `R`-independent dynamic-shell constant `C(T) ≥ 0`. -/
  shellConst : ℝ → ℝ
  /-- Nonnegativity of `C(T)`. -/
  hShellConstNonneg : ∀ T, 0 ≤ T → 0 ≤ shellConst T
  /-- Linear Grönwall differential inequality when `k > 4` (Eq. (6.20)), uniformly in `R ≥ 1`. -/
  hShellLinear : 4 < datum.k → ∀ T, 0 ≤ T → ∀ R, 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
    deriv (gradBudget R) t ≤ shellConst T * gradBudget R t
  /-- Osgood–Grönwall differential inequality when `k = 4` (Eq. (6.20)), uniformly in `R ≥ 1`. -/
  hShellOsgood : datum.k = 4 → ∀ T, 0 ≤ T → ∀ R, 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
    deriv (gradBudget R) t ≤ shellConst T * gradBudget R t * Real.log (2 + gradBudget R t)
  /-- Shrinking-cone weighted `L²` difference scalar `H_L(t)` indexed by cone radius `L > 0`. -/
  coneDiffEnergy : ℝ → ℝ → ℝ
  /-- Nonnegativity of `H_L(t)` on every finite horizon `0 ≤ t ≤ T < L`. -/
  hConeDiffNonneg : ∀ L T, 0 ≤ T → T < L → ∀ t ∈ Set.Icc 0 T, 0 ≤ coneDiffEnergy L t
  /-- Differentiability of `H_L(t)` on every finite horizon `0 ≤ t ≤ T < L`. -/
  hConeDiffDiff : ∀ L T, 0 ≤ T → T < L → ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (coneDiffEnergy L) t
  /-- Horizon-dependent shrinking-cone Grönwall rate `Λ(T) ≥ 0`. -/
  coneRate : ℝ → ℝ
  /-- Nonnegativity of `Λ(T)`. -/
  hConeRateNonneg : ∀ T, 0 ≤ T → 0 ≤ coneRate T
  /-- Shrinking-cone differential inequality `H_L'(t) ≤ Λ(T) H_L(t)` on `[0, T]` (`T < L`). -/
  hConeDiffODE : ∀ L T, 0 ≤ T → T < L → ∀ t ∈ Set.Icc 0 T,
    deriv (coneDiffEnergy L) t ≤ coneRate T * coneDiffEnergy L t

/-- Joint product of all quantitative input records on a shared context and datum,
used to verify mechanical joint consistency (sample inhabitance) in `ConsistencyWitnesses.lean`. -/
public structure JointRVMQuantitativeData where
  ctx : RVMExternalContext
  datum : AdmissibleDatum ctx
  hDatumKGe4 : 4 ≤ datum.k
  dispEnergy : DisplacementAndEnergyData ctx datum
  gradCone : GradientBudgetAndConeData ctx datum

end

end

end RVMUnbounded
