module

import Econometrics.Statistics.Sampling.SurveyTotal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A two-of-three unequal-probability survey
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace Econometrics.Statistics.Examples

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : MeasurableSpace (Finset (Fin 3)) := ⊤

private def leaveOut (i : Fin 3) : Finset (Fin 3) := Finset.univ.erase i

private def sampleLaw : Measure (Finset (Fin 3)) :=
  (1 / 2 : ℝ≥0) • Measure.dirac (leaveOut 0) +
    (1 / 3 : ℝ≥0) • Measure.dirac (leaveOut 1) +
    (1 / 6 : ℝ≥0) • Measure.dirac (leaveOut 2)

private theorem sampleLaw_real (event : Set (Finset (Fin 3))) :
    sampleLaw.real event =
      (1 / 2 : ℝ) * event.indicator 1 (leaveOut 0) +
      (1 / 3 : ℝ) * event.indicator 1 (leaveOut 1) +
      (1 / 6 : ℝ) * event.indicator 1 (leaveOut 2) := by
  rw [sampleLaw, measureReal_add_apply, measureReal_add_apply]
  norm_num [Measure.dirac_real_apply]

private instance : IsProbabilityMeasure sampleLaw := by
  constructor
  apply (ENNReal.toReal_eq_one_iff (sampleLaw Set.univ)).mp
  change sampleLaw.real Set.univ = 1
  rw [sampleLaw_real]
  norm_num

private theorem leaveOut_card (i : Fin 3) : (leaveOut i).card = 2 := by
  unfold leaveOut
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

/-- Two distinct units are sampled almost surely. -/
example : ∀ᵐ s ∂sampleLaw, s.card = 2 := by
  rw [ae_iff, ← measureReal_eq_zero_iff, sampleLaw_real]
  simp [leaveOut_card]

private def inclusionProbability (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 2 else if i = 1 then 2 / 3 else 5 / 6

private theorem sampleLaw_inclusion (i : Fin 3) :
    sampleLaw.real {s | i ∈ s} = inclusionProbability i := by
  rw [sampleLaw_real]
  fin_cases i <;> norm_num [Set.indicator_apply, leaveOut, inclusionProbability]

private def surveyDesign : SurveyTotal.Design (Fin 3) where
  law := sampleLaw
  isProbability := inferInstance
  inclusion_pos i := by
    rw [sampleLaw_inclusion]
    fin_cases i <;> norm_num [inclusionProbability]

private theorem inclusion (i : Fin 3) : surveyDesign.inclusion i = inclusionProbability i :=
  sampleLaw_inclusion i

private theorem jointInclusion (i j : Fin 3) :
    surveyDesign.jointInclusion i j =
      if i = j then inclusionProbability i else inclusionProbability i + inclusionProbability j - 1 := by
  change sampleLaw.real {s | i ∈ s ∧ j ∈ s} = _
  rw [sampleLaw_real]
  fin_cases i <;> fin_cases j <;> norm_num [Set.indicator_apply, leaveOut, inclusionProbability]

private def outcome (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then 2 else 5

private def observedOutcome (s : Finset (Fin 3)) (i : Fin 3) : ℝ :=
  if i ∈ s then outcome i else 0

private theorem observed_agreement (i : Fin 3) (s : Finset (Fin 3)) (hi : i ∈ s) :
    observedOutcome s i = outcome i := by simp [observedOutcome, hi]

/-- The unequal-probability sample gives an unbiased total of eight. -/
example : (∫ s, surveyDesign.htTotal outcome s ∂sampleLaw) = 8 := by
  change (∫ s, surveyDesign.htTotal outcome s ∂surveyDesign.law) = 8
  rw [surveyDesign.integral_htTotal]
  norm_num [outcome, Fin.sum_univ_succ]

private theorem surveyVariance : Var[surveyDesign.htTotal outcome; surveyDesign.law] = 2 := by
  rw [surveyDesign.variance_htTotal]
  norm_num [inclusion, jointInclusion, inclusionProbability, outcome, Fin.sum_univ_succ]

/-- Every pair has positive inclusion probability. The exact design variance and
the expected variance estimator based on sampled values both equal two. -/
example :
    Var[surveyDesign.htTotal outcome; surveyDesign.law] = 2 ∧
    (∫ s, surveyDesign.varianceEstimate observedOutcome s ∂sampleLaw) = 2 := by
  have positivePairs (i j : Fin 3) : 0 < surveyDesign.jointInclusion i j := by
    fin_cases i <;> fin_cases j <;> norm_num [inclusion, jointInclusion, inclusionProbability]
  refine ⟨surveyVariance, ?_⟩
  change (∫ s, surveyDesign.varianceEstimate observedOutcome s ∂surveyDesign.law) = 2
  exact (surveyDesign.integral_varianceEstimate_eq_variance observedOutcome outcome
    observed_agreement positivePairs).trans surveyVariance

end

end Econometrics.Statistics.Examples
