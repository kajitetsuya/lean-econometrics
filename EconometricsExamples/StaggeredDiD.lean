module

public import Econometrics.Causal.StaggeredDiD
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two adoption cohorts and a never-treated cohort

Cohorts adopt at dates one and two, or never. Untreated outcomes share a unit time
trend. The first cohort's effect rises from one to four, so the already-treated cohort
is an invalid comparison for the second cohort at date two.
-/

@[expose] public section

open Econometrics.Causal.StaggeredDiD
open scoped BigOperators

namespace Econometrics.Examples.StaggeredDiD

def cohortFor (u : Fin 3) : Cohort :=
  if u = 0 then some 1 else if u = 1 then some 2 else none

def path (u : Fin 3) (c : Cohort) (t : ℕ) : ℝ :=
  (t : ℝ) + (u.val : ℝ) +
    (if c = some 1 ∧ 1 ≤ t then (if t = 1 then 1 else 4)
     else if c = some 2 ∧ 2 ≤ t then 3 else 0)

noncomputable def study : Model (Fin 3) where
  mass u := if u = 1 then 1 / 2 else 1 / 4
  mass_nonneg u := by split <;> norm_num
  mass_sum := by norm_num [Fin.sum_univ_three]
  cohort := cohortFor
  outcome := path

theorem study_noAnticipation : study.NoAnticipation := by
  intro u t h
  fin_cases u
  · have ht : t < 1 := by simpa [UntreatedThrough, study, cohortFor] using h
    simp [Model.observedOutcome, study, cohortFor, path, Nat.not_le_of_lt ht]
  · have ht : t < 2 := by simpa [UntreatedThrough, study, cohortFor] using h
    simp [Model.observedOutcome, study, cohortFor, path, Nat.not_le_of_lt ht]
  · simp [Model.observedOutcome, study, cohortFor]

theorem mass_first : study.cohortMass (some 1) = 1 / 4 := by
  norm_num [Model.cohortMass, Model.cellWeight, study, cohortFor, Fin.sum_univ_three]

theorem mass_second : study.cohortMass (some 2) = 1 / 2 := by
  norm_num [Model.cohortMass, Model.cellWeight, study, cohortFor, Fin.sum_univ_three]

theorem mass_never : study.cohortMass none = 1 / 4 := by
  norm_num [Model.cohortMass, Model.cellWeight, study, cohortFor, Fin.sum_univ_three]

theorem potential_first (c : Cohort) (t : ℕ) :
    study.potentialMean (some 1) c t = path 0 c t := by
  unfold Model.potentialMean
  rw [mass_first]
  norm_num [Model.cellWeight, study, cohortFor, Fin.sum_univ_three]

theorem potential_second (c : Cohort) (t : ℕ) :
    study.potentialMean (some 2) c t = path 1 c t := by
  unfold Model.potentialMean
  rw [mass_second]
  norm_num [Model.cellWeight, study, cohortFor, Fin.sum_univ_three]

theorem potential_never (c : Cohort) (t : ℕ) :
    study.potentialMean none c t = path 2 c t := by
  unfold Model.potentialMean
  rw [mass_never]
  norm_num [Model.cellWeight, study, cohortFor, Fin.sum_univ_three]

theorem first_trend_second (b t : ℕ) : study.ParallelTrends (some 1) (some 2) b t := by
  simp only [Model.ParallelTrends, potential_first, potential_second]
  norm_num [path]

theorem first_trend_never (b t : ℕ) : study.ParallelTrends (some 1) none b t := by
  simp only [Model.ParallelTrends, potential_first, potential_never]
  norm_num [path]

theorem second_trend_never (b t : ℕ) : study.ParallelTrends (some 2) none b t := by
  simp only [Model.ParallelTrends, potential_second, potential_never]
  norm_num [path]

theorem att_first_early : study.att (some 1) 1 = 1 := by
  norm_num [Model.att, potential_first, path]

theorem att_first_late : study.att (some 1) 2 = 4 := by
  norm_num [Model.att, potential_first, path]

theorem att_second : study.att (some 2) 2 = 3 := by
  norm_num [Model.att, potential_second, path]

/-- The later cohort is an admissible comparison before its adoption. -/
example : study.observed.did (some 1) (some 2) 0 1 = 1 := by
  rw [study.cohortTime_eq_att 1 0 1 (some 2) (by decide) (by decide) (by decide)
    study_noAnticipation (first_trend_second 0 1) (by rw [mass_first, mass_second]; norm_num),
    att_first_early]

/-- The never-treated cohort is a valid comparison for the second cohort. -/
example : study.observed.did (some 2) none 1 2 = 3 := by
  rw [study.cohortTime_eq_att 2 1 2 none (by decide) (by decide) trivial
    study_noAnticipation (second_trend_never 1 2) (by rw [mass_second, mass_never]; norm_num),
    att_second]

/-- The earlier cohort has already adopted. Its changing effect gives a contrast of
zero instead of the second cohort's effect of three. -/
example : ¬ UntreatedThrough (some 1) 2 ∧ study.observed.did (some 2) (some 1) 1 2 = 0 := by
  refine ⟨by decide, ?_⟩
  norm_num [ObservedMoments.did, Model.observed_mean_eq_potentialMean,
    potential_first, potential_second, path]

end Econometrics.Examples.StaggeredDiD
