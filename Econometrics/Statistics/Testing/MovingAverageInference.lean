module

public import Econometrics.Statistics.Sampling.MovingAverage
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic.Linarith

/-!
# Confidence intervals for the mean of a dependent score

The innovations have known variance one, which is also the long-run variance of the
equally weighted moving-average score. Substituting an estimated long-run variance would
require an additional consistency result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace Econometrics.Statistics

variable {Ω : Type*}

/-- Symmetric interval for the sample mean, using known long-run variance one. -/
noncomputable def unitVarianceMeanInterval
    (score : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (scoreSampleMean score n ω - c / Real.sqrt n) (scoreSampleMean score n ω + c / Real.sqrt n)

private theorem mem_meanInterval_shifted_iff
    (score : ℕ → Ω → ℝ) (c θ : ℝ) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    θ ∈ unitVarianceMeanInterval (fun k ω => θ + score k ω) c n ω ↔
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, score k ω) ∈ Set.Icc (-c) c := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have rootPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnReal
  have meanShift :
      scoreSampleMean (fun k ω => θ + score k ω) n ω = θ + scoreSampleMean score n ω := by
    unfold scoreSampleMean
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_div]
    rw [mul_div_cancel_left₀ θ hnReal.ne']
  have normalized : Real.sqrt n * scoreSampleMean score n ω =
      (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, score k ω := by
    have rootSq : (n : ℝ) = Real.sqrt n * Real.sqrt n := by
      rw [← pow_two, Real.sq_sqrt hnReal.le]
    unfold scoreSampleMean
    rw [← mul_div_assoc]
    calc
      _ = (Real.sqrt n * ∑ k ∈ Finset.range n, score k ω) / (Real.sqrt n * Real.sqrt n) :=
        congrArg (fun d => (Real.sqrt n * ∑ k ∈ Finset.range n, score k ω) / d) rootSq
      _ = _ := by rw [mul_div_mul_left _ _ rootPos.ne', div_eq_inv_mul]
  rw [unitVarianceMeanInterval, meanShift, ← normalized]
  change θ + scoreSampleMean score n ω - c / Real.sqrt n ≤ θ ∧
      θ ≤ θ + scoreSampleMean score n ω + c / Real.sqrt n ↔
    -c ≤ Real.sqrt n * scoreSampleMean score n ω ∧ Real.sqrt n * scoreSampleMean score n ω ≤ c
  rw [mul_comm (Real.sqrt n), ← div_le_iff₀ rootPos, ← le_div_iff₀ rootPos, neg_div]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The known-variance interval covers the mean with limiting probability equal to the
standard normal mass between the chosen symmetric cutoffs. -/
theorem tendsto_coverage_movingAverageScore
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (knownVariance : Var[innovation 0; μ] = 1) (θ c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω |
      θ ∈ unitVarianceMeanInterval (fun k ω => θ + movingAverageScore innovation k ω) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  have gaussianLaw : HasLaw id (gaussianReal 0 Var[innovation 0; μ].toNNReal) (gaussianReal 0 1) := by
    simpa only [knownVariance, Real.toNNReal_one] using
      (HasLaw.id (μ := gaussianReal 0 1))
  have clt := tendstoInDistribution_movingAverageScore innovation hindep hident hLp centered id gaussianLaw
  have coverage := tendsto_measureReal_gaussian_interval clt (HasLaw.id (μ := gaussianReal 0 1)) c hc
  refine coverage.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  exact (mem_meanInterval_shifted_iff (movingAverageScore innovation) c θ n hn ω).symm

end Econometrics.Statistics
