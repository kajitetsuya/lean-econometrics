module

import Econometrics.Statistics.Sampling.DeltaMethod
import Econometrics.Statistics.Sampling.CovarianceDecay
import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A boundary transformation on increasing samples -/

open MeasureTheory ProbabilityTheory Econometrics.Statistics Filter Set
open scoped Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Examples.ChangingExperiments

abbrev Sample (n : ℕ) := Fin (n+1) → ℝ

def law (P : Measure ℝ) (n : ℕ) : Measure (Sample n) := Measure.pi (fun _ => P)
variable (P : Measure ℝ) [IsProbabilityMeasure P]

local instance (n : ℕ) : IsProbabilityMeasure (law P n) := by unfold law; infer_instance

def rate (n : ℕ) := (n : ℝ) + 1
def stat (n : ℕ) (ω : Sample n) := |ω 0| / rate n

theorem rate_limit : Tendsto rate atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem stat_limit : TendstoInDistribution (fun n ω => rate n • (stat n ω - 0))
    atTop (abs : ℝ → ℝ) (law P) P := by
  have he (n : ℕ) (ω : Sample n) : rate n • (stat n ω - 0) = |ω 0| := by
    have hr : rate n ≠ 0 := by unfold rate; positivity
    rw [stat, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hr]
  have heval (n : ℕ) : IdentDistrib (fun ω : Sample n => |ω 0|) (abs : ℝ → ℝ) (law P n) P := by
    have h : IdentDistrib (fun ω : Sample n => ω 0) id (law P n) P :=
      ⟨(measurable_pi_apply _).aemeasurable, measurable_id.aemeasurable,
        (measurePreserving_eval (fun _ : Fin (n+1) => P) 0).map_eq.trans Measure.map_id.symm⟩
    exact h.comp continuous_abs.measurable
  simp_rw [he]
  exact tendstoInDistribution_of_identDistrib 0
    (fun n => (heval 0).trans (heval n).symm) (heval 0)

/-- The ambient derivative at zero does not exist. -/
theorem boundary : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  not_differentiableAt_abs_zero

theorem transformed : TendstoInDistribution (fun n ω => rate n • (|stat n ω| - |(0 : ℝ)|))
    atTop (abs : ℝ → ℝ) (law P) P := by
  have h : HasFDerivWithinAt (abs : ℝ → ℝ) (ContinuousLinearMap.id ℝ ℝ) (Ici 0) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).hasFDerivWithinAt.congr
      (fun _ hx => abs_of_nonneg hx) (abs_zero)
  refine tendstoInDistribution_deltaMethodWithin rate_limit (stat_limit P) ?_ h ?_
  · have hp (n : ℕ) (ω : Sample n) : stat n ω ∈ Ici 0 := by
      change 0 ≤ stat n ω
      unfold stat rate
      positivity
    simp [hp]
  · intro n
    have hm : Measurable (stat n) :=
      (continuous_abs.measurable.comp
        (show Measurable (fun ω : Sample n => ω 0) from measurable_pi_apply 0)).div_const (rate n)
    have hr : Measurable (fun _ : Sample n => rate n) := measurable_const
    have hz : Measurable (fun _ : Sample n => |(0 : ℝ)|) := measurable_const
    exact (hr.smul ((continuous_abs.measurable.comp hm).sub hz)).aemeasurable

theorem bounded : BoundedAlong (law P) (fun n ω => rate n • (stat n ω - 0)) :=
  boundedAlong_of_tendstoInDistribution (stat_limit P)

theorem negligible : NegligibleAlong (law P) (fun n ω => stat n ω - 0) :=
  negligibleAlong_of_bounded_scaled_error rate_limit (bounded P)

/-- The two inputs depend on the very same draw. -/
theorem scaled_square : NegligibleAlong (law P)
    (fun n ω => (rate n * stat n ω) * stat n ω) := by
  simpa only [sub_zero, smul_eq_mul, ContinuousLinearMap.lsmul_apply] using
    (bounded P).bilinear (negligible P) (ContinuousLinearMap.lsmul ℝ ℝ)

theorem acceptance (s : Set ℝ) (hs : MeasurableSet s)
    (hb : (P.map (abs : ℝ → ℝ)) (frontier s) = 0) :
    Tendsto (fun n => (law P n).real {ω | rate n • (stat n ω - 0) ∈ s})
      atTop (𝓝 (P.real {x | |x| ∈ s})) :=
  tendsto_measureReal_acceptance (stat_limit P) hs hb

/-- A triangular weighted sum with uncorrelated entries within each row.
The number of entries and all of their marginal laws may change. -/
theorem weighted_array {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (p : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (p n)]
    (Y : (n : ℕ) → Fin (n+1) → Ω n → ℝ) (w : (n : ℕ) → Fin (n+1) → ℝ)
    (hy : ∀ n i, MemLp (Y n i) 2 (p n))
    (ho : ∀ n i j, i ≠ j → cov[Y n i, Y n j; p n] = 0)
    (hv : Tendsto (fun n => ∑ i, w n i ^ 2 * Var[Y n i; p n]) atTop (𝓝 0)) :
    NegligibleAlong p (fun n ω =>
      (∑ i, w n i * Y n i ω) - ∑ i, w n i * ∫ x, Y n i x ∂p n) := by
  have h := covarianceSum_centered_lln (P := p) (fun n => (Finset.univ : Finset (Fin (n+1))))
    (fun _ => 1) (fun n i ω => w n i * Y n i ω)
    (fun n i _ => (hy n i).const_mul _)
  have he (n : ℕ) (i : Fin (n+1)) :
      (∑ j, cov[fun ω => w n i * Y n i ω, fun ω => w n j * Y n j ω; p n]) =
        w n i ^ 2 * Var[Y n i; p n] := by
    rw [Finset.sum_eq_single i]
    · rw [covariance_self ((hy n i).aemeasurable.const_mul _), variance_const_mul]
    · intro j _ hj
      rw [covariance_const_mul_left, covariance_const_mul_right, ho n i j hj.symm]
      ring
    · simp
  simp only [he, one_pow, one_mul, integral_const_mul] at h
  exact h hv

#print axioms weighted_array
#print axioms transformed
#print axioms scaled_square
#print axioms acceptance
end Econometrics.Examples.ChangingExperiments
