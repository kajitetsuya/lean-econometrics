module

import Econometrics.Causal.Randomization.SharpNull
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

open MeasureTheory

namespace Econometrics.Causal.Examples

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : MeasurableSpace (Bool → Bool) := ⊤

private def profile (arm : Bool) (i : Bool) : Bool := if i then !arm else arm

private def trialLaw : Measure (Bool → Bool) :=
  ProbabilityTheory.bernoulliMeasure (profile false) (profile true) ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure trialLaw :=
  inferInstanceAs (IsProbabilityMeasure
    (ProbabilityTheory.bernoulliMeasure (profile false) (profile true) ⟨1 / 2, by norm_num⟩))

private def score (z : Bool → Bool) (y : Bool → ℝ) : ℝ :=
  if z false then y false - y true else y true - y false

private def observedOutcome (i : Bool) : ℝ := if i then 0 else 1

private theorem trialLaw_real_apply (s : Set (Bool → Bool)) :
    trialLaw.real s = if profile false ∈ s then
      (if profile true ∈ s then 1 else 1 / 2) else
      (if profile true ∈ s then 1 / 2 else 0) := by
  classical
  rw [trialLaw, ProbabilityTheory.bernoulliMeasure_real_apply _
    MeasurableSpace.measurableSet_top]
  norm_num

/-- At the realized treated-minus-control difference of one, zero is rejected at level one half. -/
example : 0 ∉ sharpNullConfidenceSet trialLaw score (1 / 2)
    (profile true) observedOutcome := by
  apply Classical.not_not.mpr
  change sharpNullPValue trialLaw score 0 (profile true) observedOutcome ≤ (1 / 2)
  -- This is the boundary p-value, hence rejection uses the weak inequality.
  simp only [sharpNullPValue, Statistics.randomizationPValue]
  rw [trialLaw_real_apply]
  norm_num [profile, score, observedOutcome, additiveAssignmentOutcome, imputeControl]

/-- The candidate effect of one fits a constant schedule and is retained. -/
example : 1 ∈ sharpNullConfidenceSet trialLaw score (1 / 2)
    (profile true) observedOutcome := by
  change ¬ sharpNullPValue trialLaw score 1 (profile true) observedOutcome ≤ (1 / 2)
  simp only [sharpNullPValue, Statistics.randomizationPValue]
  rw [trialLaw_real_apply]
  norm_num [profile, score, observedOutcome, additiveAssignmentOutcome, imputeControl]

/-- Coverage follows under every constant effect and control schedule in this two-unit trial. -/
example (control : Bool → ℝ) (τ : ℝ) :
    1 - (1 / 2 : ℝ) ≤ trialLaw.real {z | τ ∈ sharpNullConfidenceSet trialLaw score
      (1 / 2) z (additiveAssignmentOutcome control τ z)} :=
  coverage_sharpNullConfidenceSet trialLaw score control τ (by norm_num)
    MeasurableSpace.measurableSet_top

/-- The finite-tail theorem also calibrates a law with unequal masses. -/
example :
    let μ := ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 3 : ℝ), by norm_num⟩
    μ.real {z | Statistics.randomizationPValue μ (fun b => if b then 1 else 0) z
      ≤ (1 / 3 : ℝ)} ≤ 1 / 3 := by
  dsimp only
  exact Statistics.measureReal_randomizationPValue_le _ _ (by norm_num)

/-- Ties at every assignment give a p-value of one. -/
example (z : Bool → Bool) : Statistics.randomizationPValue trialLaw (fun _ => 7) z = 1 :=
  Statistics.randomizationPValue_const trialLaw 7 z

end
end Econometrics.Causal.Examples
