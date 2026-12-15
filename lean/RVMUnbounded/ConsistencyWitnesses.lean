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
# Mechanical Joint Sample-Inhabitance Witnesses for Quantitative Records

Explicit sample inhabitance witnesses proving that every quantitative input record in
`RVMUnbounded.Core` is non-empty both individually and jointly (`JointRVMQuantitativeData`),
in two explicitly distinguished regimes visible in the theorem types:
1. `k = 4` endpoint with `E_ext ≡ 0` (exact energy conservation regime);
2. `k = 5 > 4` with `¬ E_ext ≡ 0` (general external electric-field regime).

## Scope Honesty
These witnesses demonstrate **sample inhabitance (logical non-vacuity / parameter-record
consistency)** of the quantitative structures in `Core.lean`; they are NOT PDE existence
proofs for the physical RVM system.
-/

@[expose] public section

noncomputable section

namespace RVMUnbounded

/-- Sample external-field context with `E_ext ≡ 0`. -/
def sampleContextZeroEExt : RVMExternalContext where
  numSpecies := 2
  hSpeciesPos := by norm_num
  mMin := 1
  mMax := 2
  eMax := 1
  hmMinPos := by norm_num
  hmOrder := by norm_num
  heMaxNonneg := by norm_num
  eExtSup := fun _ => 0
  heExtNonneg := fun _ _ => le_refl 0
  zeroExternalElectric := True
  hZeroExternalElectric := fun _ _ _ => rfl

/-- Sample external-field context with nonzero `E_ext`. -/
def sampleContextGeneralExt : RVMExternalContext where
  numSpecies := 2
  hSpeciesPos := by norm_num
  mMin := 1
  mMax := 2
  eMax := 1
  hmMinPos := by norm_num
  hmOrder := by norm_num
  heMaxNonneg := by norm_num
  eExtSup := fun _ => 1
  heExtNonneg := fun _ _ => by norm_num
  zeroExternalElectric := False
  hZeroExternalElectric := fun h => False.elim h

/-- Sample `k = 4` endpoint admissible datum. -/
def sampleDatumK4 (ctx : RVMExternalContext) : AdmissibleDatum ctx where
  k := 4
  hk := by norm_num
  C0 := 1
  hC0 := by norm_num
  H0 := 1
  hH0 := by norm_num
  regOrder := 2
  kTilde := 7 / 2
  hkTilde := by norm_num
  hkTildeLe := by norm_num

/-- Sample `k = 5 > 4` admissible datum. -/
def sampleDatumK5 (ctx : RVMExternalContext) : AdmissibleDatum ctx where
  k := 5
  hk := by norm_num
  C0 := 1
  hC0 := by norm_num
  H0 := 1
  hH0 := by norm_num
  regOrder := 2
  kTilde := 4
  hkTilde := by norm_num
  hkTildeLe := by norm_num

/-- Sample witness of `DisplacementAndEnergyData` for any context and datum. -/
def sampleDispEnergyData (ctx : RVMExternalContext)
    (datum : AdmissibleDatum ctx) : DisplacementAndEnergyData ctx datum where
  n0 := fun _ => 5
  hn0 := fun _ _ => le_refl 5
  c0 := fun _ => 1
  hc0 := fun _ _ => by norm_num
  dispNorm := fun _ _ => 0
  dispPhys := fun _ _ => 0
  hDispScale := fun _ _ _ _ => by simp
  hThresholdHit := fun _ _ _ _ N _ hle => by
    exfalso
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    linarith
  energyTraj := fun _ => datum.H0
  hEnergyInit := rfl
  hEnergyDiff := fun _ _ _ _ => differentiableAt_const datum.H0
  hEnergyBalance := fun T hT _ _ => by
    rw [deriv_const, abs_zero]
    unfold lambdaExt
    have h1 : 0 ≤ ctx.eMax / ctx.mMin := div_nonneg ctx.heMaxNonneg (le_of_lt ctx.hmMinPos)
    have h2 : 0 ≤ ctx.eExtSup T := ctx.heExtNonneg T hT
    exact mul_nonneg (mul_nonneg h1 h2) datum.hH0

/-- Sample witness of `GradientBudgetAndConeData` for any context and datum. -/
def sampleGradConeData (ctx : RVMExternalContext)
    (datum : AdmissibleDatum ctx) : GradientBudgetAndConeData ctx datum where
  gradBudget := fun _ _ => 2
  hGradInit := fun _ _ => rfl
  hGradGeTwo := fun _ _ _ _ => le_refl 2
  hGradDiff := fun _ _ _ _ _ _ => differentiableAt_const 2
  shellConst := fun _ => 0
  hShellConstNonneg := fun _ _ => le_refl 0
  hShellLinear := fun _ _ _ _ _ _ _ => by simp [deriv_const]
  hShellOsgood := fun _ _ _ _ _ _ _ => by simp [deriv_const]
  coneDiffEnergy := fun _ _ => 0
  hConeDiffNonneg := fun _ _ _ _ _ _ => le_refl 0
  hConeDiffDiff := fun _ _ _ _ _ _ => differentiableAt_const 0
  coneRate := fun _ => 0
  hConeRateNonneg := fun _ _ => le_refl 0
  hConeDiffODE := fun _ _ _ _ _ _ => by simp [deriv_const]

/-- Sample inhabitance of `RVMExternalContext`. -/
public theorem nonempty_external_context : Nonempty RVMExternalContext :=
  ⟨sampleContextZeroEExt⟩

/-- Mechanical **joint** sample inhabitance at the `k = 4` endpoint with `E_ext ≡ 0`. -/
public theorem nonempty_joint_data_k4_zero_eext :
    ∃ j : JointRVMQuantitativeData, j.datum.k = 4 ∧ j.ctx.zeroExternalElectric :=
  ⟨{ ctx := sampleContextZeroEExt
     datum := sampleDatumK4 sampleContextZeroEExt
     hDatumKGe4 := by simp [sampleDatumK4]
     dispEnergy := sampleDispEnergyData sampleContextZeroEExt (sampleDatumK4 sampleContextZeroEExt)
     gradCone := sampleGradConeData sampleContextZeroEExt (sampleDatumK4 sampleContextZeroEExt) },
   rfl, trivial⟩

/-- Mechanical **joint** sample inhabitance at `k > 4` (`k = 5`) with `¬ E_ext ≡ 0`. -/
public theorem nonempty_joint_data_k_gt_4_general_ext :
    ∃ j : JointRVMQuantitativeData, 4 < j.datum.k ∧ ¬ j.ctx.zeroExternalElectric :=
  ⟨{ ctx := sampleContextGeneralExt
     datum := sampleDatumK5 sampleContextGeneralExt
     hDatumKGe4 := by norm_num [sampleDatumK5]
     dispEnergy := sampleDispEnergyData sampleContextGeneralExt (sampleDatumK5 sampleContextGeneralExt)
     gradCone := sampleGradConeData sampleContextGeneralExt (sampleDatumK5 sampleContextGeneralExt) },
   by norm_num [sampleDatumK5], id⟩

end RVMUnbounded

end

end
