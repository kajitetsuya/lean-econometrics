module

import Econometrics.Causal.DoublyRobust
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Weighting and augmentation with fallible nuisance functions
-/

open scoped BigOperators

namespace Econometrics.Causal.Examples

open AdjustmentModel

private def responseValue (y : Bool) : ℝ := if y then 1 else 0

/-- Treatment is more common in the stratum with the higher treated potential outcome. -/
private noncomputable def weightingModel : AdjustmentModel (Option Bool) Bool where
  mass x a y₀ y₁ := match x with
    | none => 0
    | some x =>
        if y₀ = false ∧ y₁ = x then
          if a = x then 3 / 8 else 1 / 8
        else 0
  mass_nonneg := by
    intro x a y₀ y₁
    cases x with
    | none => norm_num
    | some x => cases x <;> cases a <;> cases y₀ <;> cases y₁ <;> norm_num
  mass_sum := by norm_num [Fintype.sum_option, Fintype.sum_bool]

private theorem weightingModel_exchangeable : weightingModel.MeanExchangeable responseValue := by
  intro x a _
  cases x with
  | none => cases a <;>
      norm_num [stratumMoment, armMoment, covariateMass, armMass, observedLaw, potentialLaw,
        weightingModel, responseValue, Fintype.sum_bool]
  | some x => cases x <;> cases a <;>
      norm_num [stratumMoment, armMoment, covariateMass, armMass, observedLaw, potentialLaw,
        weightingModel, responseValue, Fintype.sum_bool]

private theorem weightingModel_overlap : weightingModel.PositiveOverlap := by
  intro x a hx
  cases x with
  | none =>
      norm_num [covariateMass, armMass, observedLaw, potentialLaw, weightingModel, Fintype.sum_bool] at hx
  | some x => cases x <;> cases a <;>
      norm_num [armMass, observedLaw, potentialLaw, weightingModel, Fintype.sum_bool]

private noncomputable def constantPropensity (x : Option Bool) : ℝ :=
  match x with
  | none => 0
  | some _ => 1 / 2

private def zeroRegression (_ : Option Bool) : ℝ := 0

private theorem constantPropensity_nonzero_on_support (x : Option Bool)
    (hx : 0 < covariateMass weightingModel.observedLaw x) : constantPropensity x ≠ 0 := by
  cases x with
  | none =>
      norm_num [covariateMass, armMass, observedLaw, potentialLaw, weightingModel, Fintype.sum_bool] at hx
  | some x => norm_num [constantPropensity]

private theorem target_mean : weightingModel.armMean responseValue true = 1 / 2 := by
  norm_num [armMean, stratumMoment, potentialLaw, weightingModel, responseValue, Fintype.sum_option,
    Fintype.sum_bool]

/-- The correctly weighted expectation recovers the treated mean even though the two occupied
strata have different treatment probabilities. -/
example :
    ipwArmMean responseValue weightingModel.observedLaw true
      (fun x => armPropensity weightingModel.observedLaw x true) = 1 / 2 := by
  exact (weightingModel.ipwArmMean_eq_armMean responseValue true
    weightingModel_exchangeable weightingModel_overlap).trans target_mean

/-- A constant candidate propensity and a zero candidate regression both miss their targets
in the stratum with a positive treated outcome. -/
example :
    constantPropensity (some true) ≠ armPropensity weightingModel.observedLaw (some true) true ∧
    zeroRegression (some true) ≠ armRegression responseValue weightingModel.observedLaw (some true) true := by
  norm_num [constantPropensity, zeroRegression, armPropensity, armRegression, armMoment, covariateMass,
    armMass, observedLaw, potentialLaw, weightingModel, responseValue, Fintype.sum_bool]

/-- A correct regression and a correct propensity each recover the same treated mean in the
two singly correct augmented specifications. -/
example :
    drArmMean responseValue weightingModel.observedLaw true constantPropensity
        (fun x => armRegression responseValue weightingModel.observedLaw x true) = 1 / 2 ∧
    drArmMean responseValue weightingModel.observedLaw true
        (fun x => armPropensity weightingModel.observedLaw x true) zeroRegression = 1 / 2 := by
  constructor
  · exact (weightingModel.drArmMean_eq_armMean_of_regression responseValue true constantPropensity
      (fun x => armRegression responseValue weightingModel.observedLaw x true)
      weightingModel_exchangeable weightingModel_overlap constantPropensity_nonzero_on_support
      (fun _ _ => rfl)).trans target_mean
  · refine (weightingModel.drArmMean_eq_armMean_of_propensity responseValue true
      (fun x => armPropensity weightingModel.observedLaw x true) zeroRegression
      weightingModel_exchangeable weightingModel_overlap ?_ (fun _ _ => rfl)).trans target_mean
    intro x hx
    exact div_ne_zero (weightingModel_overlap x true hx).ne' hx.ne'

private theorem wrongBoth_bias :
    armBias responseValue weightingModel.observedLaw true constantPropensity zeroRegression = 1 / 4 := by
  norm_num [armBias, armPropensity, armRegression, armMoment, covariateMass, armMass, observedLaw,
    potentialLaw, weightingModel, responseValue, constantPropensity, zeroRegression,
    Fintype.sum_option, Fintype.sum_bool]

/-- With both nuisance functions wrong, the augmented expectation is three quarters and its
bias is one quarter. The proposed propensity vanishes in the zero-mass stratum. -/
example :
    drArmMean responseValue weightingModel.observedLaw true constantPropensity zeroRegression = 3 / 4 ∧
    drArmMean responseValue weightingModel.observedLaw true constantPropensity zeroRegression -
        weightingModel.armMean responseValue true =
      armBias responseValue weightingModel.observedLaw true constantPropensity zeroRegression ∧
    armBias responseValue weightingModel.observedLaw true constantPropensity zeroRegression = 1 / 4 := by
  have bias := weightingModel.drArmMean_sub_armMean responseValue true constantPropensity zeroRegression
    weightingModel_exchangeable weightingModel_overlap constantPropensity_nonzero_on_support
  refine ⟨?_, bias, wrongBoth_bias⟩
  rw [drArmMean_eq_stratumFormula]
  norm_num [armMoment, covariateMass, armMass, observedLaw, potentialLaw, weightingModel,
    responseValue, constantPropensity, zeroRegression, Fintype.sum_option, Fintype.sum_bool]

end Econometrics.Causal.Examples
