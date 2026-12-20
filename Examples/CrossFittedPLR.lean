module

public import Econometrics.Estimation.FiniteCrossFittedPLR
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Econometrics.Estimation.CrossFitted Econometrics.Estimation.ScoreRecovery
open scoped Topology

namespace Econometrics.Estimation.Examples

noncomputable def crossFitBinaryLaw : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi (fun _ => fair.prod fair)

instance : IsProbabilityMeasure crossFitBinaryLaw := by unfold crossFitBinaryLaw; infer_instance

theorem crossFitBinary_measurable (k : ℕ) : Measurable (fun z : ℕ → Bool × Bool => z k) :=
  measurable_pi_apply k

theorem crossFitBinary_independent : iIndepFun (fun k (z : ℕ → Bool × Bool) => z k) crossFitBinaryLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => fair.prod fair)
    (X := fun _ (z : Bool × Bool) => z) (fun _ => measurable_id)

theorem crossFitBinary_hasLaw (k : ℕ) : HasLaw (fun z : ℕ → Bool × Bool => z k) (fair.prod fair) crossFitBinaryLaw :=
  ⟨(crossFitBinary_measurable k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

set_option maxHeartbeats 400000 in
/-- Both score applications use the same explicit product law of independently
randomized draws. The partially linear learner fits its unknown conditional outcome
mean on the opposite half. -/
example (a c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => crossFitBinaryLaw.real {ω | 0 ∈ scoreConfidenceSet
      (learnedLocationScore (fun k ω => sign (ω k).1)
        (fun k ω => a + sign (ω k).2)) c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) :=
  learnedLocationScore_coverage (μ := crossFitBinaryLaw)
    (fun k (ω : ℕ → Bool × Bool) => ω k) crossFitBinary_measurable
    crossFitBinary_independent crossFitBinary_hasLaw a c hc

end Econometrics.Estimation.Examples
