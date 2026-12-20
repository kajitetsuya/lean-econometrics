module

import Econometrics.Causal.TrialTransport
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Econometrics.Identification
open Econometrics.Causal.TrialTransport
open scoped BigOperators ENNReal

namespace Econometrics.Causal.Examples

private noncomputable def sourceMass (x r : Bool) : ℝ :=
  if r then (if x then 1/8 else 3/8) else 1/4

private noncomputable def trial : Model Bool Bool Bool Bool where
  source :=
    { response := fun u a => u && a
      mass := fun xr _ u => if u = xr.1 then sourceMass xr.1 xr.2 / 2 else 0
      nonneg := by
        rintro ⟨x,r⟩ a u
        cases x <;> cases r <;> cases u <;> norm_num [sourceMass]
      normalized := by norm_num [sourceMass, Fintype.sum_prod_type, Fintype.sum_bool] }
  target x u := if u = x then (if x then 3/4 else 1/4) else 0
  nonneg := by intro x u; cases x <;> cases u <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]

private def value (y : Bool) : ℝ := if y then 1 else 0

example : FinitePolicy.Model.stratumMass trial.observed.1 true /
    (∑ x, FinitePolicy.Model.stratumMass trial.observed.1 x) = 1/4 ∧ trial.observed.2 true = 3/4 := by
  norm_num [trial,sourceMass,Model.observed,FinitePolicy.Model.stratumMass,FinitePolicy.Model.actionMass,
    FinitePolicy.Model.observed,FinitePolicy.Model.responseCell,Fintype.sum_bool]

/-- The participant population has treated success probability one quarter.
Standardizing to the separately sampled target gives three quarters. -/
example : Model.standardized trial.observed value true = 3/4 ∧
    trial.targetMean value true = 3/4 := by
  have hR : trial.TrialRandomized := by
    intro x a u
    cases x <;> cases a <;> cases u <;>
      norm_num [trial, sourceMass, Model.observed, FinitePolicy.Model.observed,
        FinitePolicy.Model.responseCell, FinitePolicy.Model.stratumMass, FinitePolicy.Model.actionMass,
        Fintype.sum_bool]
  have hG : trial.Generalizable value true := by
    intro x
    cases x <;> norm_num [trial, sourceMass, value, Model.observed, Model.targetMoment,
      FinitePolicy.Model.observed, FinitePolicy.Model.responseCell, FinitePolicy.Model.potentialMoment,
      FinitePolicy.Model.potentialCell, FinitePolicy.Model.stratumMass, FinitePolicy.Model.actionMass, Fintype.sum_bool]
  have hO : trial.Overlap true := by
    intro x _
    cases x <;> norm_num [trial, sourceMass, Model.observed, FinitePolicy.Model.observed,
      FinitePolicy.Model.responseCell, FinitePolicy.Model.stratumMass, FinitePolicy.Model.actionMass,
      Fintype.sum_bool]
  have h : trial.targetMean value true = 3/4 := by
    norm_num [trial,value,Model.targetMean,Model.targetMoment,Fintype.sum_bool]
  exact ⟨(trial.targetMean_eq_standardized value true hR hG hO).symm.trans h,h⟩

private noncomputable def noSupport (higher : Bool) : Model Bool Bool Bool Bool where
  source :=
    { response := fun u a => u && a && higher
      mass := fun xr _ u => if xr.1 = false ∧ xr.2 = true ∧ u = false then 1/2 else 0
      nonneg := by rintro ⟨x,r⟩ a u; split <;> norm_num
      normalized := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num }
  target x u := if x = true ∧ u = true then 1 else 0
  nonneg := by intro x u; split <;> norm_num
  normalized := by
    simp only [Fintype.sum_bool]
    norm_num

private theorem noSupport_randomized (b : Bool) : (noSupport b).TrialRandomized := by
  intro x a u
  cases x <;> cases a <;> cases u <;> cases b <;>
    norm_num [noSupport, Model.observed, FinitePolicy.Model.observed, FinitePolicy.Model.responseCell,
      FinitePolicy.Model.stratumMass, FinitePolicy.Model.actionMass, Fintype.sum_bool]

private theorem noSupport_generalizable (b : Bool) : (noSupport b).Generalizable value true := by
  intro x
  cases x <;> cases b <;> norm_num [noSupport, value, Model.observed, Model.targetMoment,
    FinitePolicy.Model.observed, FinitePolicy.Model.responseCell, FinitePolicy.Model.potentialMoment,
    FinitePolicy.Model.potentialCell, FinitePolicy.Model.stratumMass, FinitePolicy.Model.actionMass, Fintype.sum_bool]

/-- Without trial participation at the target covariate, the target effect can vary
across observationally equivalent models even under the remaining assumptions. -/
example : ¬ PointIdentified (fun q : Model Bool Bool Bool Bool =>
      q.TrialRandomized ∧ q.Generalizable value true)
    Model.observed (fun q => q.targetMean value true) (noSupport false).observed := by
  apply not_pointIdentified_of_ne (noSupport false) (noSupport true)
    ⟨noSupport_randomized false,noSupport_generalizable false⟩ rfl
    ⟨noSupport_randomized true,noSupport_generalizable true⟩
  · apply Prod.ext
    · funext x a y
      cases x <;> cases a <;> cases y <;>
        norm_num [noSupport, Model.observed, FinitePolicy.Model.observed,
          FinitePolicy.Model.responseCell, Fintype.sum_bool]
    · rfl
  · norm_num [Model.targetMean, Model.targetMoment, noSupport,value,Fintype.sum_bool]

private def wage (x : Bool) : ℝ := if x then 2 else 1
private theorem wage_measurable : Measurable wage := measurable_of_finite _
private noncomputable def covariates : Measure Bool :=
  bernoulliMeasure true false ⟨3/4,by norm_num⟩
private instance : IsProbabilityMeasure covariates := by unfold covariates; infer_instance

/-- Under the target covariate law the wage CDF at 3/2 is one quarter. -/
example : (counterfactual covariates (Kernel.deterministic wage wage_measurable)).real
    (Set.Iic (3/2 : ℝ)) = 1/4 := by
  let s := Set.Iic (3/2 : ℝ)
  have hs : MeasurableSet s := measurableSet_Iic
  have he : (fun x => Kernel.deterministic wage wage_measurable x s) = ({false} : Set Bool).indicator 1 := by
    funext x
    rw [Kernel.deterministic_apply' wage_measurable x hs]
    cases x <;> norm_num [wage,s,Set.indicator]
  unfold Measure.real
  rw [counterfactual_apply _ _ hs, he, lintegral_indicator_one (measurableSet_singleton _)]
  change covariates.real {false} = 1/4
  unfold covariates
  classical
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  norm_num

end Econometrics.Causal.Examples
