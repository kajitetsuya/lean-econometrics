module

import Econometrics.Statistics.Testing.MovingAverageInference
import Mathlib.Tactic.NormNum

/-!
# A mean interval for serially dependent scores
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

namespace Econometrics.Statistics.Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Adjacent scores are correlated even though the innovations are independent. The interval
with half-width `1 / √n` has limiting coverage equal to the standard normal mass on `[-1, 1]`. -/
example (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (knownVariance : Var[innovation 0; μ] = 1) (θ : ℝ) :
    (∀ k, cov[movingAverageScore innovation k, movingAverageScore innovation (k + 1); μ] = 1 / 4) ∧
      Tendsto (fun n => μ.real {ω |
        θ ∈ unitVarianceMeanInterval (fun k ω => θ + movingAverageScore innovation k ω) 1 n ω})
        atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-1) 1))) := by
  constructor
  · intro k
    rw [covariance_movingAverageScore_succ innovation hindep hident hLp k, knownVariance]
  · exact tendsto_coverage_movingAverageScore innovation hindep hident hLp centered knownVariance θ 1
      (by norm_num)

end Econometrics.Statistics.Examples
