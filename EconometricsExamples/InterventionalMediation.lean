module

import Econometrics.Causal.InterventionalMediation
import Mathlib.Tactic.NormNum

open Econometrics.Causal.InterventionalMediation
open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.Examples

private noncomputable def population : Model Unit Bool (Bool × Bool) (Bool × Bool) where
  mediator u a := if a then u.1 || u.2 else u.1 && u.2
  response _ a m := (a,m)
  mass _ _ _ := 1/8
  nonneg := by norm_num
  normalized := by norm_num [Fintype.sum_bool,Fintype.sum_prod_type]

private def score (y : Bool × Bool) : ℝ :=
  (if y.1 then 2 else 0) + (if y.2 then 4 else 0)

private theorem medEx : population.MediatorExchangeable := by
  intro x a m
  cases x
  cases a <;> cases m <;>
    norm_num [population, Model.potentialMediatorMass, Model.armMass, Model.baselineMass,
      Model.mediatorMass, Model.observed, Fintype.sum_bool,Fintype.sum_prod_type]

private theorem outcomeEx : population.ResponseExchangeable score := by
  intro x a m
  cases x
  cases a <;> cases m <;>
    norm_num [population,score, Model.potentialOutcomeMoment, Model.recordedMoment,
      Model.baselineMass,Model.armMass, Model.mediatorMass, Model.observed, Fintype.sum_bool,Fintype.sum_prod_type]

private theorem overlap (a b : Bool) : population.Overlap a b := by
  intro x m _
  cases x
  cases a <;> cases b <;> cases m <;>
    norm_num [population, Model.armMass, Model.mediatorMass, Model.observed, Fintype.sum_bool,Fintype.sum_prod_type]

/-- The mediator probability increases from one quarter to three quarters.
The interventional contrast totals four, with both components equal to two. -/
example : population.direct score = 2 ∧ population.indirect score = 2 ∧
    population.intervention score true true - population.intervention score false false = 4 := by
  simp only [Model.direct, Model.indirect, population.intervention_eq_functional score _ _
    medEx outcomeEx (overlap _ _)]
  norm_num [Model.functional, population, score, Model.recordedMoment, Model.baselineMass,
    Model.armMass, Model.mediatorMass, Model.observed, Fintype.sum_bool,Fintype.sum_prod_type]

example :
    PointIdentified (fun p : Model Unit Bool (Bool × Bool) (Bool × Bool) =>
      p.MediatorExchangeable ∧ p.ResponseExchangeable score ∧ p.Overlap true false)
      Model.observed (fun p => p.intervention score true false) population.observed :=
  population.pointIdentified_intervention score true false medEx outcomeEx (overlap true false)

end Econometrics.Causal.Examples
