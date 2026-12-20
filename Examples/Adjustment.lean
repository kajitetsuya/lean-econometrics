module

import Econometrics.Causal.Adjustment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Finite adjustment with and without overlap
-/

namespace Econometrics.Causal.Examples

open AdjustmentModel
open Econometrics.Identification
open scoped BigOperators

private def binaryValue (y : Bool) : ℝ := if y then 1 else 0

/-- Two equal-size strata and one zero-mass stratum. Within each occupied stratum, treatment
matches the stratum with probability three quarters. The control outcome is zero and the treated
outcome equals the stratum indicator. -/
private noncomputable def overlapModel : AdjustmentModel (Option Bool) Bool where
  mass x a y0 y1 := match x with
    | none => 0
    | some x => if y0 = false ∧ y1 = x then
        if a = x then 3 / 8 else 1 / 8
        else 0
  mass_nonneg := by
    intro x a y0 y1
    cases x with
    | none => norm_num
    | some x => cases x <;> cases a <;> cases y0 <;> cases y1 <;> norm_num
  mass_sum := by norm_num [Fintype.sum_option, Fintype.sum_bool]

/-- The observed law selects the potential outcome corresponding to the realized assignment. -/
example (x a y : Bool) :
    overlapModel.observedLaw (some x) a y = (if y = (a && x) then
      if a = x then (3 : ℝ) / 8 else 1 / 8
      else 0) := by
  cases x <;> cases a <;> cases y <;>
    norm_num [AdjustmentModel.observedLaw, potentialLaw, overlapModel, Fintype.sum_bool]

/-- The empty stratum has zero observed mass and contributes zero to standardization. -/
example : covariateMass overlapModel.observedLaw none = 0 := by
  norm_num [covariateMass, armMass, AdjustmentModel.observedLaw, potentialLaw, overlapModel,
    Fintype.sum_bool]

private theorem overlapModel_exchangeable : overlapModel.MeanExchangeable binaryValue := by
  intro x a _
  cases x with
  | none => cases a <;>
      norm_num [stratumMoment, armMoment, covariateMass, armMass, AdjustmentModel.observedLaw,
        potentialLaw, overlapModel, binaryValue, Fintype.sum_bool]
  | some x => cases x <;> cases a <;>
    norm_num [stratumMoment, armMoment, covariateMass, armMass, AdjustmentModel.observedLaw,
      potentialLaw, overlapModel, binaryValue, Fintype.sum_bool]

private theorem overlapModel_overlap : overlapModel.PositiveOverlap := by
  intro x a hx
  cases x with
  | none =>
      norm_num [covariateMass, armMass, AdjustmentModel.observedLaw, potentialLaw, overlapModel,
        Fintype.sum_bool] at hx
  | some x => cases x <;> cases a <;>
      norm_num [armMass, AdjustmentModel.observedLaw, potentialLaw, overlapModel, Fintype.sum_bool]

/-- Both arm means are point identified in the overlap model class. -/
example (a : Bool) :
    PointIdentified (fun m : AdjustmentModel (Option Bool) Bool =>
        m.MeanExchangeable binaryValue ∧ m.PositiveOverlap)
      AdjustmentModel.observedLaw (fun m => m.armMean binaryValue a) overlapModel.observedLaw :=
  pointIdentified_armMean binaryValue a overlapModel overlapModel_exchangeable overlapModel_overlap

/-- The average treatment effect is point identified in the overlap model class. -/
example :
    PointIdentified (fun m : AdjustmentModel (Option Bool) Bool =>
        m.MeanExchangeable binaryValue ∧ m.PositiveOverlap)
      AdjustmentModel.observedLaw (fun m => m.ate binaryValue) overlapModel.observedLaw :=
  pointIdentified_ate binaryValue overlapModel overlapModel_exchangeable overlapModel_overlap

/-- The standardized treated mean is one half and the standardized control mean is zero,
so the average treatment effect is one half. -/
example :
    standardizedMean binaryValue overlapModel.observedLaw true = 1 / 2 ∧
    standardizedMean binaryValue overlapModel.observedLaw false = 0 ∧
    overlapModel.ate binaryValue = 1 / 2 := by
  rw [overlapModel.ate_eq_standardized binaryValue overlapModel_exchangeable overlapModel_overlap]
  norm_num [standardizedMean, armMoment, covariateMass, armMass, AdjustmentModel.observedLaw,
    potentialLaw, overlapModel, binaryValue, Fintype.sum_option, Fintype.sum_bool]

/-- With deterministic treatment by stratum, the treated outcome in the control stratum
can differ between models with identical observations. -/
private noncomputable def noOverlapModel (missing : Bool) : AdjustmentModel Bool Bool where
  mass x a y0 y1 := if a = x ∧ y0 = false ∧ y1 = (x || missing) then 1 / 2 else 0
  mass_nonneg := by
    intro x a y0 y1
    cases missing <;> cases x <;> cases a <;> cases y0 <;> cases y1 <;> norm_num
  mass_sum := by cases missing <;> norm_num [Fintype.sum_bool]

private theorem noOverlapModel_exchangeable (missing : Bool) :
    (noOverlapModel missing).MeanExchangeable binaryValue := by
  intro x a _
  cases missing <;> cases x <;> cases a <;>
    norm_num [stratumMoment, armMoment, covariateMass, armMass, AdjustmentModel.observedLaw,
      potentialLaw, noOverlapModel, binaryValue, Fintype.sum_bool]

/-- The control stratum has positive mass but no treated observations in either model. -/
example (missing : Bool) :
    covariateMass (noOverlapModel missing).observedLaw false = 1 / 2 ∧
    armMass (noOverlapModel missing).observedLaw false true = 0 := by
  cases missing <;>
    norm_num [covariateMass, armMass, AdjustmentModel.observedLaw, potentialLaw, noOverlapModel,
      Fintype.sum_bool]

private theorem noOverlapModel_treatedMeans :
    (noOverlapModel false).armMean binaryValue true = 1 / 2 ∧
    (noOverlapModel true).armMean binaryValue true = 1 := by
  norm_num [armMean, stratumMoment, potentialLaw, noOverlapModel, binaryValue, Fintype.sum_bool]

/-- Mean exchangeability alone allows two models with this same observed law and different
population treated means. -/
example :
    ¬ PointIdentified (fun m : AdjustmentModel Bool Bool => m.MeanExchangeable binaryValue)
      AdjustmentModel.observedLaw (fun m => m.armMean binaryValue true)
      (noOverlapModel false).observedLaw := by
  refine not_pointIdentified_of_ne (noOverlapModel false) (noOverlapModel true)
    (noOverlapModel_exchangeable false) rfl (noOverlapModel_exchangeable true) ?_ ?_
  · funext x a y
    cases x <;> cases a <;> cases y <;>
      norm_num [AdjustmentModel.observedLaw, potentialLaw, noOverlapModel, Fintype.sum_bool]
  · rw [noOverlapModel_treatedMeans.1, noOverlapModel_treatedMeans.2]
    norm_num

end Econometrics.Causal.Examples
