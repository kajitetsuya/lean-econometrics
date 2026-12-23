module

import Econometrics.Causal.StaggeredDiDAggregation
import EconometricsExamples.StaggeredDiD
import Mathlib.Tactic.NormNum

/-!
# Event-time aggregation with a changing cohort set

Both adoption cohorts enter at event time zero, with weights one third and two
thirds. At event time one the second cohort is outside the observation window,
so the first cohort has weight one.
-/

open Econometrics.Causal.StaggeredDiD Econometrics.Examples.StaggeredDiD
open scoped BigOperators

namespace Econometrics.Examples.StaggeredDiDAggregation

private def rule : AggregationRule where
  cohorts := {1, 2}
  horizon := 2
  comparison _ := none

private theorem included_zero : rule.included study.observed 0 = {1, 2} := by
  ext g
  rw [rule.mem_included]
  change (g ∈ ({1, 2} : Finset ℕ) ∧ rule.Eligible study.observed 0 g) ↔ _
  constructor
  · exact And.left
  · intro hg
    refine ⟨hg, ?_⟩
    simp at hg
    rcases hg with rfl | rfl <;>
      norm_num [AggregationRule.Eligible, rule, Model.observed, mass_first, mass_second, mass_never,
        UntreatedThrough]

private theorem included_one : rule.included study.observed 1 = {1} := by
  ext g
  rw [rule.mem_included]
  change (g ∈ ({1, 2} : Finset ℕ) ∧ rule.Eligible study.observed 1 g) ↔ g ∈ ({1} : Finset ℕ)
  constructor
  · rintro ⟨hg, he⟩
    simp at hg
    rcases hg with rfl | rfl
    · simp
    · norm_num [AggregationRule.Eligible, rule] at he
  · intro hg
    simp at hg
    subst g
    norm_num [AggregationRule.Eligible, rule, Model.observed, mass_first, mass_never,
      UntreatedThrough]

private theorem weight_zero_first : rule.weight study.observed 0 1 = 1 / 3 := by
  rw [rule.weight_eq_of_mem _ _ _ (by simp [included_zero])]
  unfold AggregationRule.totalMass
  rw [included_zero]
  norm_num [Model.observed, mass_first, mass_second]

private theorem weight_zero_second : rule.weight study.observed 0 2 = 2 / 3 := by
  rw [rule.weight_eq_of_mem _ _ _ (by simp [included_zero])]
  unfold AggregationRule.totalMass
  rw [included_zero]
  norm_num [Model.observed, mass_first, mass_second]

private theorem weight_one_first : rule.weight study.observed 1 1 = 1 := by
  rw [rule.weight_eq_of_mem _ _ _ (by simp [included_one])]
  unfold AggregationRule.totalMass
  rw [included_one]
  norm_num [Model.observed, mass_first]

example : rule.weight study.observed 1 2 = 0 := by
  norm_num [AggregationRule.weight, included_one]

private theorem admissible_zero : rule.Admissible 0 study := by
  refine ⟨study_noAnticipation, ⟨1, by simp [included_zero]⟩, ?_⟩
  intro g hg
  rw [included_zero] at hg
  simp at hg
  rcases hg with rfl | rfl
  · exact first_trend_never 0 1
  · exact second_trend_never 1 2

private theorem admissible_one : rule.Admissible 1 study := by
  refine ⟨study_noAnticipation, ⟨1, by simp [included_one]⟩, ?_⟩
  intro g hg
  rw [included_one] at hg
  simp at hg
  subst g
  exact first_trend_never 0 2

example : rule.observedAggregate study.observed 0 = 7 / 3 := by
  rw [rule.observedAggregate_eq_targetAggregate study 0 admissible_zero]
  norm_num [AggregationRule.targetAggregate, included_zero,
    weight_zero_first, weight_zero_second, att_first_early, att_second]

example : rule.observedAggregate study.observed 1 = 4 := by
  rw [rule.observedAggregate_eq_targetAggregate study 1 admissible_one]
  norm_num [AggregationRule.targetAggregate, included_one, weight_one_first, att_first_late]

end Econometrics.Examples.StaggeredDiDAggregation
