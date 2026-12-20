import Econometrics
import Econometrics.Estimation.TwoStepCoverage

/-! # Public client for the observable two-step interval -/

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open Econometrics.Estimation Econometrics.Estimation.TwoStepSample
open scoped Topology Matrix ProbabilityTheory

namespace Walkthrough.TwoStepGMM

/-- The same rule is evaluated at each fixed coefficient, including zero.
Only the sampling law supplies β through the outcomes. -/
theorem coverage95 (β : ℝ) :
    Tendsto (fun n => law.real {ω | β ∈ observedInterval
      (fun k => Z (ω k)) (fun k => D (ω k)) (fun k => Y β (ω k)) n (1/20)})
      atTop (𝓝 (19/20)) := by
  rw [show (19/20 : ℝ) = 1 - 1/20 by norm_num]
  exact coverage β (by norm_num) (by norm_num)

/-- A strictly positive variance reduction relative to empirical 2SLS. -/
theorem variance_gain :
    Var[fun ω => (GMM.loading A₀ 1 *ᵥ S ω) 0; G] -
      Var[fun ω => (GMM.loading A₀ V⁻¹ *ᵥ S ω) 0; G] = 81/650 := by
  rw [identity_limit_variance, efficient_limit_variance]
  norm_num

/-- Even on an empty sample the public rule is defined. -/
theorem empty_sample (z : ℕ → Fin 2 → ℝ) (d y : ℕ → ℝ) (α : ℝ) :
    observedInterval z d y 0 α = Set.univ := by
  simp [observedInterval, normalContrastInterval]

end Walkthrough.TwoStepGMM
