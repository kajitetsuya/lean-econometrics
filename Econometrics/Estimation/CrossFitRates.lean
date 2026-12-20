module

public import Econometrics.Estimation.PartiallyLinearRates
public import Econometrics.Estimation.CrossFittedATE

/-!
# Augmented treatment-score product rates
-/

@[expose] public section

open MeasureTheory Filter Econometrics.Statistics.HeldOut
open scoped Topology BigOperators

namespace Econometrics.Estimation.CrossFitted

variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype K]

open Econometrics.Causal.AdjustmentModel in
/-- For an augmented treatment score, covariate-weighted products of the
propensity and outcome-regression errors control the aggregate fold bias. -/
theorem tendsto_drArm_replacement {X Y : Type*} [Fintype X] [Fintype Y]
    (v : Y → ℝ) (law : X → Bool → Y → ℝ) (a : Bool)
    (η : ℝ) (hη : 0 < η) (hMass : ∀ x, 0 ≤ covariateMass law x)
    (size : K → ℕ → ℕ) (e m : K → ℕ → Ω → X → ℝ)
    (he : ∀ k n ω x, η ≤ e k n ω x) (center : K → ℕ → Ω → ℝ)
    (hsize : ∀ k n, size k n ≤ n)
    (hcenter : ∀ k, TendstoInMeasure μ (fun n ω => Real.sqrt (size k n) * center k n ω)
      atTop (fun _ => 0))
    (hRate : ∀ k, TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n * (η⁻¹ *
      ∑ x, covariateMass law x *
        (|m k n ω x - armRegression v law x a| * |e k n ω x - armPropensity law x a|)))
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n * ∑ k, ((size k n : ℝ)/n) *
      (center k n ω + armBias v law a (e k n ω) (m k n ω))) atTop (fun _ => 0) := by
  apply tendstoInMeasure_scaled_fold_replacement size center
    (fun k n ω => armBias v law a (e k n ω) (m k n ω)) hsize hcenter
  intro k
  apply tendstoInMeasure_of_abs_le_bound _ _ ?_ (hRate k)
  intro n ω
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (abs_armBias_le v law a _ _ η hη (he k n ω) hMass) (Real.sqrt_nonneg _)

end Econometrics.Estimation.CrossFitted
