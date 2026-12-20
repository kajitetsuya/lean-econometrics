module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Econometrics.Statistics.Sampling.BartlettMovingAverage
public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Econometrics.Statistics.Testing.FeasibleMovingAverage
import Econometrics.Statistics.Sampling.FDistribution
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Equal predictive accuracy under serial dependence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

namespace Econometrics.Statistics

variable {Ω : Type*}

/-- The loss of the first forecast minus the loss of the second forecast. -/
def lossDifferential (first second : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  first t ω - second t ω

/-- Equal expected loss at every index. -/
def EqualExpectedLoss [MeasurableSpace Ω] (μ : Measure Ω) (first second : ℕ → Ω → ℝ) : Prop :=
  ∀ t, Integrable (first t) μ ∧ Integrable (second t) μ ∧
    (∫ ω, first t ω ∂μ) = ∫ ω, second t ω ∂μ

/-- Strict two-sided rejection for the studentized sample average. The statistic is
zero at a zero variance estimate, so nonnegative cutoffs never reject there. -/
noncomputable def predictiveAccuracyReject (first second : ℕ → Ω → ℝ)
    (lrv : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) : Set Ω :=
  {ω | c < |Real.sqrt n * scoreSampleMean (lossDifferential first second) n ω /
    Real.sqrt (lrv n ω)|}

/-- A Gaussian cutoff is calibrated at level `α` when its symmetric tail has that mass. -/
def CalibratedNormalCutoff (c α : ℝ) : Prop :=
  0 ≤ c ∧ 1 - (gaussianReal 0 1).real (Set.Icc (-c) c) = α

/-- Every interior nominal level admits an exact two-sided standard normal cutoff. -/
theorem exists_calibratedNormalCutoff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c, CalibratedNormalCutoff c α := by
  let Z := gaussianReal 0 1
  let f (z : ℝ) := |z|
  let ν := Z.map f
  have hmf : Measurable f := by unfold f; fun_prop
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ := Z) hmf.aemeasurable).2 inferInstance
  let : NullSingletonClass Z := nullSingletonClass_gaussianReal (by simp)
  let : NullSingletonClass ν := by
    refine ⟨fun x => ?_⟩
    change Z.map f {x} = 0
    rw [Measure.map_apply hmf (measurableSet_singleton x)]
    apply measure_mono_null (t := ({x, -x} : Set ℝ)) ?_
      (((Set.finite_singleton (-x)).insert x).measure_zero Z)
    intro z hz
    change |z| = x at hz
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h] at hz
      simp [hz]
    · rw [abs_of_nonpos h] at hz
      have hz' : z = -x := (neg_neg z).symm.trans (congrArg Neg.neg hz)
      simp [hz']
  obtain ⟨c, hc⟩ := exists_criticalValue_of_nullSingletonClass ν hα₀ hα₁
  have hc₀ : 0 ≤ c := by
    by_contra! h
    have hAll : f ⁻¹' Set.Ioi c = Set.univ := Set.eq_univ_of_forall fun z =>
      lt_of_lt_of_le h (abs_nonneg z)
    have hOne : ν.real (Set.Ioi c) = 1 := by
      simp only [Measure.real, ν, Measure.map_apply hmf measurableSet_Ioi, hAll,
        measure_univ, ENNReal.toReal_one]
    exact hα₁.ne (hc.symm.trans hOne)
  have hTail : f ⁻¹' Set.Ioi c = (Set.Icc (-c) c)ᶜ := by
    ext z
    change c < |z| ↔ ¬z ∈ Set.Icc (-c) c
    rw [← not_le, abs_le, Set.mem_Icc]
  have hEq : ν.real (Set.Ioi c) = Z.real (Set.Icc (-c) c)ᶜ := by
    simp only [Measure.real, ν, Measure.map_apply hmf measurableSet_Ioi, hTail]
  rw [hEq, measureReal_compl measurableSet_Icc, probReal_univ] at hc
  exact ⟨c, hc₀, hc⟩

/-- The terminal null CLT and consistent positive long-run variance yield asymptotic
rejection at the calibrated level. The variance estimate may use the same sample. -/
theorem tendsto_predictiveAccuracyReject [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (first second lrv : ℕ → Ω → ℝ) {v c α : ℝ}
    (hv : 0 < v) (hc : CalibratedNormalCutoff c α)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n * scoreSampleMean (lossDifferential first second) n ω)
      atTop (fun z : ℝ => Real.sqrt v * z) (fun _ => μ) (gaussianReal 0 1))
    (hvar : TendstoInMeasure μ lrv atTop (fun _ => v))
    (hm : ∀ n, AEMeasurable (lrv n) μ) :
    Tendsto (fun n => μ.real (predictiveAccuracyReject first second lrv c n)) atTop (𝓝 α) := by
  have hs := (Real.sqrt_pos.2 hv).ne'
  have hrecip := tendstoInMeasure_continuousAt_const hvar
    ((continuousAt_inv₀ hs).comp Real.continuous_sqrt.continuousAt)
  have hdist := tendstoInDistribution_studentized hs hclt hrecip fun n =>
    (Real.continuous_sqrt.measurable.comp_aemeasurable (hm n)).inv
  have hcov := tendsto_measureReal_gaussian_interval hdist HasLaw.id c hc.1
  have htail := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcov
  rw [hc.2] at htail
  refine htail.congr fun n => ?_
  let stat (ω : Ω) := Real.sqrt n * scoreSampleMean (lossDifferential first second) n ω /
    Real.sqrt (lrv n ω)
  have hevent : predictiveAccuracyReject first second lrv c n =
      ({ω | stat ω ∈ Set.Icc (-c) c} : Set Ω)ᶜ := by
    ext ω
    change c < |stat ω| ↔ ¬stat ω ∈ Set.Icc (-c) c
    rw [← not_le, abs_le, Set.mem_Icc]
  rw [hevent, measureReal_compl₀]
  · simp [stat]
  · exact hdist.forall_aemeasurable n |>.nullMeasurable measurableSet_Icc

/-- An observed response whose squared loss difference between forecasts zero and one
is the moving-average score. -/
noncomputable def movingAverageForecastOutcome (innovation : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (1 + movingAverageScore innovation t ω) / 2

/-- Squared forecast error relative to a fixed forecast. -/
def constantForecastSquaredLoss (outcome : ℕ → Ω → ℝ) (forecast : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (outcome t ω - forecast)^2

theorem lossDifferential_movingAverageForecast (innovation : ℕ → Ω → ℝ) :
    lossDifferential (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 0)
      (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 1) =
      movingAverageScore innovation := by
  funext t ω
  simp only [lossDifferential, constantForecastSquaredLoss, movingAverageForecastOutcome]
  ring

/-- Forecasts zero and one have equal expected squared loss under the centered MA(1)
response model, while the loss difference retains the serial dependence. -/
theorem equalExpectedLoss_movingAverageForecast [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (innovation : ℕ → Ω → ℝ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0) :
    EqualExpectedLoss μ
      (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 0)
      (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 1) := by
  intro t
  have hlp (k : ℕ) := (hident k).memLp_iff.mpr hLp
  have hs : MemLp (movingAverageScore innovation t) 2 μ :=
    ((hlp t).add (hlp (t + 1))).const_smul (1 / 2 : ℝ)
  have hy : MemLp (movingAverageForecastOutcome innovation t) 2 μ := by
    change MemLp (fun ω => (1 + movingAverageScore innovation t ω) / 2) 2 μ
    have hsum : MemLp (fun ω => 1 + movingAverageScore innovation t ω) 2 μ :=
      (memLp_const (1 : ℝ)).add hs
    simpa only [div_eq_mul_inv] using hsum.mul_const (2 : ℝ)⁻¹
  have hiLoss (a : ℝ) : Integrable (constantForecastSquaredLoss
      (movingAverageForecastOutcome innovation) a t) μ := by
    exact (hy.sub (memLp_const a)).integrable_sq
  refine ⟨hiLoss 0, hiLoss 1, sub_eq_zero.mp ?_⟩
  rw [← integral_sub (hiLoss 0) (hiLoss 1)]
  change (∫ ω, lossDifferential (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 0)
    (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 1) t ω ∂μ) = 0
  rw [lossDifferential_movingAverageForecast]
  exact movingAverageScore_integral_zero innovation hident hLp centered t

/-- The MA(1) terminal central limit theorem supplies the null CLT. A consistent
observable variance estimator then yields the calibrated forecast test. -/
theorem tendsto_predictiveAccuracyReject_movingAverage [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (innovation lrv : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (hv : 0 < Var[innovation 0; μ])
    (hvar : TendstoInMeasure μ lrv atTop (fun _ => Var[innovation 0; μ]))
    (hm : ∀ n, AEMeasurable (lrv n) μ) {c α : ℝ} (hc : CalibratedNormalCutoff c α) :
    Tendsto (fun n => μ.real (predictiveAccuracyReject
      (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 0)
      (constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 1) lrv c n)) atTop (𝓝 α) := by
  refine tendsto_predictiveAccuracyReject _ _ lrv hv hc ?_ hvar hm
  rw [lossDifferential_movingAverageForecast]
  simpa only [zero_add, sub_zero] using
    tendstoInDistribution_shiftedMovingAverageMean innovation hindep hident hLp centered 0

/-- The forecast test uses Bartlett computed from the observed loss differentials
and has calibrated asymptotic size under the centered MA(1) innovation model. -/
theorem tendsto_predictiveAccuracyReject_bartlettMovingAverage
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (hv : 0 < Var[innovation 0; μ]) (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (hRate : Tendsto (fun n => (B n : ℝ) / Real.sqrt n) atTop (𝓝 0))
    {c α : ℝ} (hc : CalibratedNormalCutoff c α) :
    let first := constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 0
    let second := constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 1
    Tendsto (fun n => μ.real (predictiveAccuracyReject first second
      (fun k => bartlettLRV (lossDifferential first second) k (B k)) c n)) atTop (𝓝 α) := by
  dsimp only
  rw [lossDifferential_movingAverageForecast]
  apply tendsto_predictiveAccuracyReject_movingAverage innovation
    (fun n => bartlettLRV (movingAverageScore innovation) n (B n))
    hindep hident (hLp.mono_exponent (by norm_num)) centered hv
    (tendstoInMeasure_bartlettLRV_movingAverage innovation hindep hident hLp centered B hB hRate)
    ?_ hc
  intro n
  apply aemeasurable_bartlettLRV
  intro t
  unfold movingAverageScore
  exact (((hident t).aemeasurable_fst.add (hident (t + 1)).aemeasurable_fst).const_mul _)

end Econometrics.Statistics
