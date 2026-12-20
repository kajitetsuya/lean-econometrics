module

public import Econometrics.Statistics.Sampling.MovingAverageVariance
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A feasible confidence interval for a moving-average mean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology ProbabilityTheory

namespace Econometrics.Statistics

variable {Ω : Type*}

/-- The sample mean plus or minus the cutoff times the estimated long-run standard
deviation divided by the square root of sample size. At a zero variance estimate the
interval is the singleton containing the sample mean. -/
noncomputable def feasibleMovingAverageInterval
    (score : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  let radius := c * Real.sqrt (movingAverageLRV score n ω) / Real.sqrt n
  Set.Icc (scoreSampleMean score n ω - radius) (scoreSampleMean score n ω + radius)

private theorem measurable_feasibleScoreMean [MeasurableSpace Ω]
    (score : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (score k)) (n : ℕ) :
    Measurable (scoreSampleMean score n) := by
  unfold scoreSampleMean
  fun_prop

private theorem measurable_feasibleMovingAverageLRV [MeasurableSpace Ω]
    (score : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (score k)) (n : ℕ) :
    Measurable (movingAverageLRV score n) := by
  unfold movingAverageLRV scoreSampleMean evenScores
  fun_prop

/-- For measurable observed scores, membership of any candidate mean in the interval is
a measurable event. -/
theorem measurableSet_mem_feasibleMovingAverageInterval [MeasurableSpace Ω]
    (score : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (score k)) (c θ : ℝ) (n : ℕ) :
    MeasurableSet {ω | θ ∈ feasibleMovingAverageInterval score c n ω} := by
  have hMean := measurable_feasibleScoreMean score hm n
  have hVariance := measurable_feasibleMovingAverageLRV score hm n
  have hRadius : Measurable (fun ω => c * Real.sqrt (movingAverageLRV score n ω) / Real.sqrt n) := by
    fun_prop
  exact (measurableSet_le (hMean.sub hRadius) measurable_const).inter
    (measurableSet_le measurable_const (hMean.add hRadius))

private theorem normalized_shiftedScoreMean (score : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) :
    Real.sqrt n * (scoreSampleMean (fun k ω => θ + score k ω) n ω - θ) =
      (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, score k ω := by
  cases n with
  | zero => simp
  | succ n =>
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have rootPos := Real.sqrt_pos.2 hn
      have rootSq : ((n + 1 : ℕ) : ℝ) = Real.sqrt (n + 1 : ℕ) * Real.sqrt (n + 1 : ℕ) := by
        rw [← pow_two, Real.sq_sqrt hn.le]
      simp only [scoreSampleMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, add_div, mul_div_cancel_left₀ θ hn.ne', add_sub_cancel_left]
      rw [← mul_div_assoc]
      calc
        _ = (Real.sqrt (n + 1 : ℕ) * ∑ k ∈ Finset.range (n + 1), score k ω) /
            (Real.sqrt (n + 1 : ℕ) * Real.sqrt (n + 1 : ℕ)) :=
          congrArg (fun d => (Real.sqrt (n + 1 : ℕ) * ∑ k ∈ Finset.range (n + 1), score k ω) / d) rootSq
        _ = _ := by rw [mul_div_mul_left _ _ rootPos.ne', div_eq_inv_mul]

theorem tendstoInDistribution_shiftedMovingAverageMean
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0) (θ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (scoreSampleMean (fun k ω => θ + movingAverageScore innovation k ω) n ω - θ))
      atTop (fun z : ℝ => Real.sqrt Var[innovation 0; μ] * z) (fun _ => μ) (gaussianReal 0 1) := by
  let v : ℝ := Var[innovation 0; μ]
  have hv : 0 ≤ v := variance_nonneg _ _
  have hVariance : NNReal.mk ((Real.sqrt v) ^ 2) (sq_nonneg _) = v.toNNReal :=
    Subtype.ext ((Real.sq_sqrt hv).trans (Real.coe_toNNReal v hv).symm)
  have law := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt v)
  rw [mul_zero, mul_one, hVariance] at law
  simpa only [normalized_shiftedScoreMean, v, id_eq] using
    tendstoInDistribution_movingAverageScore innovation hindep hident hLp centered _ law

private theorem aemeasurable_shiftedMovingAverageScore [MeasurableSpace Ω] {μ : Measure Ω}
    (innovation : ℕ → Ω → ℝ) (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (θ : ℝ) (k : ℕ) :
    AEMeasurable (fun ω => θ + movingAverageScore innovation k ω) μ := by
  unfold movingAverageScore
  exact (((hident k).aemeasurable_fst.add (hident (k + 1)).aemeasurable_fst).const_mul (1 / 2 : ℝ)).const_add θ

/-- Studentizing by the square root of the observable long-run variance estimate gives a
standard normal limit under the primitive i.i.d. innovation assumptions. -/
theorem tendstoInDistribution_feasibleMovingAverageStatistic
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (hVariance : 0 < Var[innovation 0; μ]) (θ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (scoreSampleMean (fun k ω => θ + movingAverageScore innovation k ω) n ω - θ) /
      Real.sqrt (movingAverageLRV (fun k ω => θ + movingAverageScore innovation k ω) n ω))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  let score (k : ℕ) (ω : Ω) := θ + movingAverageScore innovation k ω
  have hσ := (Real.sqrt_pos.2 hVariance).ne'
  have hm (n : ℕ) : AEMeasurable (fun ω => (Real.sqrt (movingAverageLRV score n ω))⁻¹) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_movingAverageLRV score (aemeasurable_shiftedMovingAverageScore innovation hident θ) n)).inv
  have reciprocal : TendstoInMeasure μ (fun n ω => (Real.sqrt (movingAverageLRV score n ω))⁻¹)
      atTop (fun _ => (Real.sqrt Var[innovation 0; μ])⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    filter_upwards [tendsto_ae_movingAverageLRV innovation hindep hident hLp θ] with ω hω
    exact (continuousAt_inv₀ hσ).tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hω)
  exact tendstoInDistribution_studentized hσ
    (tendstoInDistribution_shiftedMovingAverageMean innovation hindep hident hLp centered θ) reciprocal hm

private theorem mem_feasibleInterval_iff
    (score : ℕ → Ω → ℝ) (c θ : ℝ) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    θ ∈ feasibleMovingAverageInterval score c n ω ↔
      |Real.sqrt n * (scoreSampleMean score n ω - θ)| -
        c * Real.sqrt (movingAverageLRV score n ω) ∈ Set.Iic 0 := by
  let radius := c * Real.sqrt (movingAverageLRV score n ω)
  let center := scoreSampleMean score n ω
  have hRoot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)
  change center - radius / Real.sqrt n ≤ θ ∧ θ ≤ center + radius / Real.sqrt n ↔
    |Real.sqrt n * (center - θ)| - radius ≤ 0
  rw [sub_nonpos, abs_mul, abs_of_pos hRoot, mul_comm (Real.sqrt n), ← le_div_iff₀ hRoot, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The observable closed interval has limiting coverage equal to the standard normal mass
between the symmetric cutoffs. The proof includes the interval's singleton convention at
zero estimated variance. -/
theorem tendsto_coverage_feasibleMovingAverageInterval
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (hVariance : 0 < Var[innovation 0; μ]) (θ c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω |
      θ ∈ feasibleMovingAverageInterval (fun k ω => θ + movingAverageScore innovation k ω) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let score (k : ℕ) (ω : Ω) := θ + movingAverageScore innovation k ω
  let σ := Real.sqrt Var[innovation 0; μ]
  have hσ : 0 < σ := Real.sqrt_pos.2 hVariance
  have hClamp (z : ℝ) : |σ * z| - c * σ = σ * (|z| - c) := by
    rw [abs_mul, abs_of_pos hσ]
    ring
  let limit (z : ℝ) := |σ * z| - c * σ
  have hLimitMeas : Measurable limit := by unfold limit; fun_prop
  have hLimit := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => |p.1| - c * Real.sqrt p.2) (by fun_prop)
      (tendstoInDistribution_shiftedMovingAverageMean innovation hindep hident hLp centered θ)
      (tendstoInMeasure_movingAverageLRV innovation hindep hident hLp θ)
      (aemeasurable_movingAverageLRV score (aemeasurable_shiftedMovingAverageScore innovation hident θ))
  have boundary : ((gaussianReal 0 1).map limit) (frontier (Set.Iic (0 : ℝ))) = 0 := by
    apply measure_mono_null (frontier_Iic_subset 0)
    rw [Measure.map_apply hLimitMeas (measurableSet_singleton 0)]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by simp)
    refine measure_mono_null (t := ({-c, c} : Set ℝ)) ?_ (((Set.finite_singleton c).insert (-c)).measure_zero _)
    intro z hz
    change |σ * z| - c * σ = 0 at hz
    rw [hClamp] at hz
    have hAbs := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hσ.ne')
    rcases abs_eq_abs.mp (hAbs.trans (abs_of_nonneg hc).symm) with h | h <;> simp [h]
  have limitEvent : {z | limit z ∈ Set.Iic (0 : ℝ)} = Set.Icc (-c) c := by
    ext z
    change |σ * z| - c * σ ≤ 0 ↔ z ∈ Set.Icc (-c) c
    have hscale : σ * (|z| - c) ≤ 0 ↔ |z| - c ≤ 0 := by
      simpa only [mul_zero] using
        (mul_le_mul_iff_of_pos_left hσ : σ * (|z| - c) ≤ σ * 0 ↔ |z| - c ≤ 0)
    rw [hClamp, hscale, sub_nonpos, abs_le, Set.mem_Icc]
  have coverage := tendsto_measureReal_acceptance hLimit measurableSet_Iic boundary
  change Tendsto _ atTop (𝓝 ((gaussianReal 0 1).real {z | limit z ∈ Set.Iic (0 : ℝ)})) at coverage
  rw [limitEvent] at coverage
  refine coverage.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  exact (mem_feasibleInterval_iff score c θ n hn ω).symm

end Econometrics.Statistics
