module

import Econometrics.Estimation.CrossFittedATE
import EconometricsExamples.CrossFittedPLR

open Filter MeasureTheory ProbabilityTheory
open Econometrics.Estimation.CrossFitted Econometrics.Estimation.ScoreRecovery
open scoped Topology

namespace Econometrics.Estimation.Examples

set_option maxHeartbeats 400000 in
/-- Treatment effects vary by the binary covariate, and the observed scores use
both the learned cell outcomes and the clipped empirical propensities. -/
example (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => crossFitBinaryLaw.real {ω | (2 : ℝ) ∈ scoreConfidenceSet
      (learnedATE Prod.fst Prod.snd (fun z => finitePotential z.1 z.2) (fun k ω => ω k)) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) :=
  finiteATE_coverage (μ := crossFitBinaryLaw)
    (fun k (ω : ℕ → Bool × Bool) => ω k) crossFitBinary_measurable
    crossFitBinary_independent crossFitBinary_hasLaw c hc

end Econometrics.Estimation.Examples
