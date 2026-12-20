module

public import Econometrics.Inference.QuasiLikelihood
public import Mathlib.Probability.Independence.InfinitePi

/-!
# An explicit product-law client for misspecified Gaussian location
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Econometrics.Estimation.Examples

noncomputable section

/-- The concrete data law on all observations is the countable product of Gaussian
laws with mean `θ` and variance four. -/
def gaussianLocationIIDLaw (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal θ 4

instance (θ : ℝ) : IsProbabilityMeasure (gaussianLocationIIDLaw θ) := by
  unfold gaussianLocationIIDLaw
  infer_instance

private theorem gaussianLocationIID_indep (θ : ℝ) :
    iIndepFun (fun k (x : ℕ → ℝ) => x k) (gaussianLocationIIDLaw θ) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal θ 4)
    (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

private theorem gaussianLocationIID_hasLaw (θ : ℝ) (k : ℕ) :
    HasLaw (fun x : ℕ → ℝ => x k) (gaussianReal θ 4) (gaussianLocationIIDLaw θ) :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

/-- Consistency under the explicit joint data law. -/
theorem gaussianLocationIID_consistent (θ : ℝ) :
    TendstoInMeasure (gaussianLocationIIDLaw θ)
      (locationMean (fun k (x : ℕ → ℝ) => x k)) atTop (fun _ => θ) :=
  misspecified_location_consistent (fun k => measurable_pi_apply k)
    (gaussianLocationIID_indep θ) (gaussianLocationIID_hasLaw θ)

/-- The feasible sandwich interval under the explicit joint data law. -/
theorem gaussianLocationIID_sandwich_coverage (θ c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => (gaussianLocationIIDLaw θ).real
      {ω | θ ∈ locationSandwichInterval (fun k (x : ℕ → ℝ) => x k) c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) :=
  misspecified_location_coverage (fun k => measurable_pi_apply k)
    (gaussianLocationIID_indep θ) (gaussianLocationIID_hasLaw θ) c hc

end

end Econometrics.Estimation.Examples
