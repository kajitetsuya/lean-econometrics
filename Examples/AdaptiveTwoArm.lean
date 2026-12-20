module

import Econometrics.Inference.AdaptiveTwoArm
import Mathlib.Tactic.NormNum

/-! # A two-arm policy that reacts to the previous assignment -/

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics.AdaptiveTwoArm
open scoped Topology ProbabilityTheory

namespace Econometrics.Examples.AdaptiveTwoArm

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem policy_reacts (A : ℕ → Ω → ℝ) (k : ℕ) {ω₀ ω₁ : Ω}
    (h₀ : A k ω₀ = 0) (h₁ : A k ω₁ = 1) :
    switchPropensity A (k + 1) ω₀ = 1 / 4 ∧ switchPropensity A (k + 1) ω₁ = 3 / 4 := by
  norm_num [switchPropensity, h₀, h₁]

/-- For fixed outcomes one and minus one, the interval for their difference uses only
observed scores produced by the history-dependent policy. -/
theorem switch_policy_interval_coverage (ℱ : Filtration ℕ m) (A : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hb : ∀ k ω, A k ω = 0 ∨ A k ω = 1)
    (hlaw : ∀ k, μ[A k | ℱ k] =ᵐ[μ] switchPropensity A k)
    (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | (2 : ℝ) ∈ (switchDesign ℱ A had hb hlaw).feasibleInterval c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) :=
  (switchDesign ℱ A had hb hlaw).feasibleInterval_coverage (switchPropensity_values hb) c hc

end Econometrics.Examples.AdaptiveTwoArm

#print axioms Econometrics.Examples.AdaptiveTwoArm.switch_policy_interval_coverage
