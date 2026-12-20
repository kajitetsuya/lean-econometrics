module

import Econometrics.Causal.Attrition
import Econometrics.Causal.PrincipalStrata
import Mathlib.Tactic.NormNum

open Econometrics.Causal.Attrition Econometrics.Causal.PrincipalStrata
open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.Examples

private noncomputable def completion (high : Bool) : Model Bool Bool where
  mass x r y := if (!x = r ∧ y = (if x then high else true)) then 1/2 else 0
  nonneg := by intro x r y; cases x <;> cases r <;> cases y <;> cases high <;> norm_num
  normalized := by cases high <;> norm_num [Fintype.sum_bool]

/-- Half of the population is fully recorded with outcome one. The other
stratum is absent, so the unrestricted compatible mean spans [1/2,1]. -/
example : identifiedSet (fun _ : Model Bool Bool => True) Model.observed binaryMean
    (completion false).observed = Set.Icc (1/2) 1 := by
  rw [identifiedSet_binaryMean]
  have hL : lower (completion false).observed = 1/2 := by
    norm_num [lower, Model.observed, completion, Fintype.sum_bool]
  have hU : upper (completion false).observed = 1 := by
    norm_num [upper, Model.observed, completion, Fintype.sum_bool]
  rw [hL,hU]

private def value (b : Bool) : ℝ := if b then 1 else 0

private theorem completion_independent (high : Bool) : (completion high).MeanIndependent value := by
  intro x
  cases high <;> cases x <;> norm_num [completion,Model.MeanIndependent,
    Model.stratumMoment, Model.responseMass, Model.recordedMoment, Model.stratumMass,
    Model.observed, value, Fintype.sum_bool]

/-- Conditional mean independence alone leaves the mean undetermined at a
stratum where the response probability is zero. -/
example : ¬ PointIdentified (fun p : Model Bool Bool => p.MeanIndependent value)
    Model.observed binaryMean (completion false).observed := by
  apply not_pointIdentified_of_ne (completion false) (completion true)
    (completion_independent false) rfl (completion_independent true)
  · funext x o
    cases o with
    | none => cases x <;> norm_num [completion,Model.observed,Fintype.sum_bool]
    | some y => cases x <;> cases y <;> norm_num [completion,Model.observed]
  · norm_num [completion,binaryMean,Fintype.sum_bool]

private noncomputable def selection : Population Bool where
  mass _ := 1/2
  nonneg := by norm_num
  normalized := by norm_num [Fintype.sum_bool]
  selected u a := u || a
  outcome u _ := if u then 0 else 2

/-- The always-selected stratum has no effect. The observed treated cell also
contains the treatment-only selected type and the selected-arm difference is one. -/
example : selection.stratumEffect (true,true) = 0 ∧ selection.observedSelectedContrast = 1 := by
  norm_num [selection, Population.observedSelectedContrast, Population.observedSelectedMean,
    Population.stratumEffect, Population.stratum, Fintype.sum_bool]

end Econometrics.Causal.Examples
