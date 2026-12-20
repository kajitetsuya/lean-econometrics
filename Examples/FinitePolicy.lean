module

import Econometrics.Causal.FinitePolicy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Econometrics.Causal.FinitePolicy
open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.Examples

private noncomputable def assignment (x : Bool) (a : Fin 3) : ℝ :=
  if x then (if a = 2 then 0 else 1/2) else 1/3

private noncomputable def population : Model Bool (Fin 3) Bool Bool where
  response u a := (a == 2) || (u && (a == 1))
  mass x a u := if u = x then (if x then 2/3 else 1/3) * assignment x a else 0
  nonneg := by
    intro x a u
    cases x <;> cases u <;> fin_cases a <;> norm_num [assignment]
  normalized := by norm_num [assignment, Fintype.sum_bool, Fin.sum_univ_succ]

private noncomputable def policy : Policy Bool (Fin 3) where
  weight x a := if x then (if a = 0 then 1/4 else if a = 1 then 3/4 else 0)
    else (if a = 0 then 1/2 else 1/4)
  nonneg := by intro x a; cases x <;> fin_cases a <;> norm_num
  normalized := by intro x; cases x <;> norm_num [Fin.sum_univ_succ]

private theorem exchangeable : population.LawExchangeable := by
  intro x a y
  cases x <;> cases y <;> fin_cases a <;>
    norm_num [population, assignment, Model.potentialCell, Model.responseCell, Model.observed,
      Model.actionMass, Model.stratumMass, Fintype.sum_bool, Fin.sum_univ_succ]

private theorem overlap : population.Overlap policy := by
  intro x a _ ha
  cases x <;> fin_cases a <;>
    first | (norm_num [policy] at ha; done) |
      norm_num [population, assignment, Model.observed, Model.responseCell,
        Model.actionMass, Fintype.sum_bool]

/-- The policy excludes the unobserved third action among the heavier stratum.
The recovered policy law puts probability 7/12 on its positive outcome. -/
example :
    PointIdentified (fun q : Model Bool (Fin 3) Bool Bool =>
      q.LawExchangeable ∧ q.Overlap policy) Model.observed
      (fun q => q.policyLaw policy) population.observed ∧
    population.policyLaw policy true = 7/12 := by
  refine ⟨population.pointIdentified_policyLaw policy exchangeable overlap, ?_⟩
  norm_num [Model.policyLaw, Model.policyMoment, Model.potentialMoment, Model.potentialCell,
    Model.responseCell, population, policy, assignment, Fintype.sum_bool, Fin.sum_univ_succ]

/-- Normalizing a subgroup indicator by its observed mass recovers the policy
mean for that subgroup. -/
example : population.policyMoment policy (fun y => if y then 1 else 0)
    (fun x => if x then 3/2 else 0) = 3/4 := by
  norm_num [Model.policyMoment, Model.potentialMoment, Model.potentialCell, Model.responseCell,
    population, policy, assignment, Fintype.sum_bool, Fin.sum_univ_succ]

private noncomputable def coupling (opposite : Bool) : Model Unit Bool Bool Bool where
  response u a := if a && opposite then !u else u
  mass _ _ _ := 1/4
  nonneg := by norm_num
  normalized := by norm_num [Fintype.sum_bool]

private noncomputable def gained (p : Model Unit Bool Bool Bool) : ℝ :=
  ∑ a, ∑ u, if p.response u true = true ∧ p.response u false = false then p.mass () a u else 0

private theorem coupling_exchangeable (b : Bool) : (coupling b).LawExchangeable := by
  intro x a y
  cases x
  cases b <;> cases a <;> cases y <;>
    norm_num [coupling, Model.observed, Model.responseCell, Model.potentialCell, Model.actionMass,
      Model.stratumMass, Fintype.sum_bool]

/-- Equal treatment-arm marginals leave the fraction of individual gains undetermined. -/
example : ¬ PointIdentified (fun p : Model Unit Bool Bool Bool => p.LawExchangeable)
    Model.observed gained (coupling false).observed := by
  apply not_pointIdentified_of_ne (coupling false) (coupling true)
    (coupling_exchangeable false) rfl (coupling_exchangeable true)
  · funext x a y
    cases x
    cases a <;> cases y <;> norm_num [coupling, Model.observed, Model.responseCell, Fintype.sum_bool]
  · norm_num [gained,coupling,Fintype.sum_bool]

end Econometrics.Causal.Examples
