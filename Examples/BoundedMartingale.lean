module

import Econometrics.Inference.ReversalPolicy

/-! # Zero-variance boundary and checks for the reversal policy -/

open MeasureTheory Econometrics.Statistics Econometrics.Statistics.Reversal
open Econometrics.Statistics.BoundedMartingale
namespace Econometrics.Examples.Reversal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Zero variation forces the whole-line rule and coverage one at every sample size. -/
theorem zero_coverage (μ : Measure Ω) [IsProbabilityMeasure μ] (α : ℝ) (n : ℕ) :
    μ.real {ω | (0 : ℝ) ∈ interval (fun _ _ => 0) n α ω} = 1 := by
  simp [interval, varianceEstimate, BoundedMartingale.average, normalContrastInterval, measureReal_def]

#print axioms difference
#print axioms cond_variance
#print axioms variance_consistent
#print axioms reversal_coverage
#print axioms zero_coverage
#print axioms Difference.stabilizes
#print axioms Difference.clt
#print axioms BoundedMartingale.coverage
#print axioms interval_prefix

end Econometrics.Examples.Reversal
