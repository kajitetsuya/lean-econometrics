module

import Econometrics.Inference.GeneratedMean

open MeasureTheory ProbabilityTheory Filter
open Econometrics.Estimation Econometrics.Estimation.TwoStep
open scoped ProbabilityTheory Topology

namespace Econometrics.Estimation.Examples

/-- In the zero-derivative case only the quadratic first-step error survives. -/
example {Ω : Type*} (X Y : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) :
    generatedEstimate X Y n ω - b = locationMean Y n ω - b - locationMean X n ω ^ 2 := by
  simpa using generatedEstimate_sub X Y 0 b n ω

/-- The i.i.d. correlated Gaussian example applies the feasible score interval. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → ℝ} (hm : ∀ k, Measurable (U k)) (hi : iIndepFun U μ)
    (hLaw : ∀ k, HasLaw (U k) (gaussianReal 0 4) μ) :
    Var[generatedY U 0; μ] = 36 ∧ cov[generatedY U 0, U 0; μ] = 12 ∧
      Tendsto (fun n => μ.real {ω |
        (-1 : ℝ) ∈ generatedConfidenceSet (generatedX U 1) (generatedY U) n ω 1}) atTop
         (𝓝 ((gaussianReal 0 1).real (Set.Icc (-1) 1))) :=
  ⟨(generatedModel_covariances U (hLaw 0)).1,
    (generatedModel_covariances U (hLaw 0)).2.1,
    generatedConfidenceSet_coverage hm hi hLaw 1 zero_le_one⟩

end Econometrics.Estimation.Examples
