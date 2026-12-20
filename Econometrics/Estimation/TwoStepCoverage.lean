module

public import Econometrics.Estimation.TwoStepLimits
public import Econometrics.Estimation.TwoStepFeasible
public import Econometrics.Estimation.TwoStepObservable
import Mathlib.Tactic.NormNum

/-! # Pointwise coverage of feasible two-step GMM from an i.i.d. law -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology
noncomputable section
namespace Econometrics.Estimation.TwoStepSample
open GMM

variable (β : ℝ)

theorem twoStep_limit :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (twoStep β n ω - fun _ => β))
      atTop (fun ω => loading A₀ V⁻¹ *ᵥ S ω) (fun _ => law) G :=
  fit_limit β (weight_consistent β) (weight_measurable β) normal_efficient_ne

theorem twoStep_consistent :
    TendstoInMeasure law (twoStep β) atTop (fun _ _ => β) :=
  tendstoInMeasure_of_bounded_scaled_error
    (r := fun n => Real.sqrt n) (X := twoStep β) (x := fun _ => β)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (boundedAlong_of_tendstoInDistribution (twoStep_limit β))

/-- Sample law recorded through the observable streams. The interval function
itself has no parameter or structural error input. -/
def interval (α : ℝ) (n : ℕ) (ω : Sample) :=
  observedInterval (fun k => Z (ω k)) (fun k => D (ω k)) (fun k => Y β (ω k)) n α

theorem interval_eq (α : ℝ) (n : ℕ) (ω : Sample) :
    interval β α n ω =
      normalContrastInterval (twoStep β n ω 0) (varianceHat β n ω) (Real.sqrt n) α := rfl

theorem measurable_membership (α t : ℝ) (n : ℕ) :
    MeasurableSet {ω | t ∈ interval β α n ω} :=
  measurableSet_mem_normalContrastInterval
    ((measurable_pi_apply 0).comp (twoStep_measurable β n))
    (varianceHat_measurable β n) (Real.sqrt n) α t

/-- All uncertainty in the estimated covariance and inverse weight comes from the
same n observations. The confidence level and structural coefficient are fixed. -/
theorem coverage {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun n => law.real {ω | β ∈ interval β α n ω}) atTop (𝓝 (1 - α)) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have he : sandwich (loading A₀ V⁻¹) (scoreCovariance G S) 0 0 = 8/13 := by
    rw [S_covariance]
    exact efficient_variance
  have hp : 0 < sandwich (loading A₀ V⁻¹) (scoreCovariance G S) 0 0 := by
    rw [he]; norm_num
  have hv : TendstoInMeasure law (varianceHat β) atTop
      (fun _ => sandwich (loading A₀ V⁻¹) (scoreCovariance G S) 0 0) := by
    rw [he]; exact varianceHat_consistent β
  exact coordinate_coverage (twoStep β) (fun _ => β) (fun n => Real.sqrt n)
    (loading A₀ V⁻¹) 0 S (varianceHat β) ha ha' hr (twoStep_limit β)
    S_gaussian S_mean hv (varianceHat_measurable β) hp

end Econometrics.Estimation.TwoStepSample
