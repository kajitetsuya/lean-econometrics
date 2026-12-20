module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Feasible normal contrast intervals

The cutoff is calibrated to the mass of a symmetric interval under the standard normal law.
When the estimated variance or the deterministic normalization is nonpositive, the confidence
set is the whole real line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics

private theorem cdf_leftLim_eq_of_nullSingletonClass
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (x : ℝ) :
    Function.leftLim (cdf ν) x = cdf ν x := by
  have h : ENNReal.ofReal (cdf ν x - Function.leftLim (cdf ν) x) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf, measure_singleton]
  exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h))

/-- Each interior significance level admits a positive cutoff with the stated central mass. -/
theorem exists_normalCutoff {α : ℝ} (hα : 0 < α ∧ α < 1) :
    ∃ c : ℝ, 0 < c ∧ (gaussianReal 0 1).real (Icc (-c) c) = 1 - α := by
  let ν := gaussianReal 0 1
  let : NullSingletonClass ν := nullSingletonClass_gaussianReal (by simp)
  let mass : ℝ → ℝ := fun c => cdf ν c - cdf ν (-c)
  have hcont : Continuous (cdf ν : ℝ → ℝ) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
      ((cdf_leftLim_eq_of_nullSingletonClass ν x).trans ((cdf ν).rightLim_eq x).symm)
  have hmass : Continuous mass := hcont.sub (hcont.comp continuous_neg)
  have hlim : Tendsto mass atTop (𝓝 1) := by
    simpa only [mass, Function.comp_apply, sub_zero] using
      (tendsto_cdf_atTop ν).sub ((tendsto_cdf_atBot ν).comp tendsto_neg_atTop_atBot)
  obtain ⟨b, hb, hbMass⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (lt_mem_nhds (sub_lt_self 1 hα.1)))).exists
  have hzero : mass 0 = 0 := by simp [mass]
  have hlevel : 1 - α ∈ Icc (mass 0) (mass b) :=
    ⟨by rw [hzero]; exact (sub_pos.mpr hα.2).le, hbMass.le⟩
  obtain ⟨c, hc, hcMass⟩ := intermediate_value_Icc hb.le hmass.continuousOn hlevel
  have hcPos : 0 < c := by
    refine lt_of_le_of_ne hc.1 ?_
    rintro rfl
    rw [hzero] at hcMass
    exact (sub_pos.mpr hα.2).ne' hcMass.symm
  refine ⟨c, hcPos, ?_⟩
  change ν.real _ = _
  rw [Measure.real, ← measure_cdf ν, StieltjesFunction.measure_Icc,
    cdf_leftLim_eq_of_nullSingletonClass, ENNReal.toReal_ofReal]
  · exact hcMass
  · exact sub_nonneg.mpr ((cdf ν).mono (neg_le_self hcPos.le))

/-- Two-sided standard normal cutoff. The cutoff is set to zero outside the interior nominal
levels. -/
noncomputable def normalCutoff (α : ℝ) : ℝ :=
  if hα : 0 < α ∧ α < 1 then Classical.choose (exists_normalCutoff hα) else 0

theorem normalCutoff_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : 0 < normalCutoff α := by
  rw [normalCutoff, dite_eq_left ⟨hα₀, hα₁⟩]
  exact (Classical.choose_spec (exists_normalCutoff ⟨hα₀, hα₁⟩)).1

/-- The central standard normal interval has probability `1 - α` at its calibrated cutoff. -/
theorem gaussianReal_normalCutoff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (gaussianReal 0 1).real (Icc (-normalCutoff α) (normalCutoff α)) = 1 - α := by
  rw [normalCutoff, dite_eq_left ⟨hα₀, hα₁⟩]
  exact (Classical.choose_spec (exists_normalCutoff ⟨hα₀, hα₁⟩)).2

/-- The confidence interval for a scalar contrast. Its radius on positive input is the
normal cutoff times the estimated standard deviation divided by the normalization. -/
noncomputable def normalContrastInterval (estimate variance scale α : ℝ) : Set ℝ :=
  if 0 < variance ∧ 0 < scale then
    Icc (estimate - normalCutoff α * Real.sqrt variance / scale)
      (estimate + normalCutoff α * Real.sqrt variance / scale)
  else univ

/-- For a fixed contrast value the coverage event is measurable. -/
theorem measurableSet_mem_normalContrastInterval
    {Ω : Type*} [MeasurableSpace Ω] {estimate variance : Ω → ℝ}
    (hEstimate : Measurable estimate) (hVariance : Measurable variance) (scale α θ : ℝ) :
    MeasurableSet {ω | θ ∈ normalContrastInterval (estimate ω) (variance ω) scale α} := by
  let radius := fun ω => normalCutoff α * Real.sqrt (variance ω) / scale
  have hRadius : Measurable radius := by
    exact (measurable_const.mul (Real.continuous_sqrt.measurable.comp hVariance)).div_const _
  have hGood : MeasurableSet {ω | 0 < variance ω ∧ 0 < scale} :=
    (measurableSet_lt measurable_const hVariance).inter (MeasurableSet.const _)
  have hInside : MeasurableSet {ω | estimate ω - radius ω ≤ θ ∧ θ ≤ estimate ω + radius ω} :=
    (measurableSet_le (hEstimate.sub hRadius) measurable_const).inter
      (measurableSet_le measurable_const (hEstimate.add hRadius))
  convert hGood.ite hInside MeasurableSet.univ using 1
  ext ω
  simp only [normalContrastInterval, Set.ite, mem_union, mem_inter_iff, Set.mem_sdiff,
    mem_ofPred_eq, radius]
  by_cases h : 0 < variance ω ∧ 0 < scale
  · rw [ite_eq_left h]
    simp [h.1, h.2]
  · rw [ite_eq_right h]
    simp [h]

private theorem mem_normalContrastInterval_iff {estimate variance scale α θ : ℝ}
    (hVariance : 0 < variance) (hScale : 0 < scale) :
    θ ∈ normalContrastInterval estimate variance scale α ↔
      scale * (estimate - θ) / Real.sqrt variance ∈ Icc (-normalCutoff α) (normalCutoff α) := by
  have hRoot := Real.sqrt_pos.2 hVariance
  rw [normalContrastInterval, ite_eq_left ⟨hVariance, hScale⟩]
  simp only [mem_Icc, le_div_iff₀ hRoot, div_le_iff₀ hRoot, neg_mul]
  rw [mul_comm scale (estimate - θ), ← le_div_iff₀ hScale, ← div_le_iff₀ hScale, neg_div]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith only [hl, hr]

/-- A variance estimator with a positive probability limit is nonpositive with vanishing
probability. -/
theorem tendsto_measureReal_nonpos_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {variance : ℕ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hVar : TendstoInMeasure μ variance atTop (fun _ => v)) :
    Tendsto (fun n => μ.real {ω | variance n ω ≤ 0}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_measureReal_norm.mp hVar v hv) (fun _ => measureReal_nonneg) ?_
  intro n
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  change variance n ω ≤ 0 at hω
  change v ≤ ‖variance n ω - v‖
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hω.trans hv.le))]
  linarith

/-- With a scalar Gaussian limit of positive variance and a consistent plug-in variance,
the feasible interval has limiting coverage `1 - α`. -/
theorem normalContrastInterval_coverage
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (estimate variance : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (θ : ℝ) {σ α : ℝ} {Z : Ω' → ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hσ : 0 < σ) (hScale : ∀ᶠ n in atTop, 0 < scale n)
    (hEstimate : TendstoInDistribution (fun n ω => scale n * (estimate n ω - θ)) atTop
      (fun ω => σ * Z ω) (fun _ => μ) ν)
    (hVariance : TendstoInMeasure μ variance atTop (fun _ => σ ^ 2))
    (hMeasVar : ∀ n, Measurable (variance n)) (hZ : HasLaw Z (gaussianReal 0 1) ν) :
    Tendsto (fun n => μ.real {ω | θ ∈ normalContrastInterval
      (estimate n ω) (variance n ω) (scale n) α}) atTop (𝓝 (1 - α)) := by
  have hRoot : Real.sqrt (σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have hInv : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) (σ ^ 2) :=
    Real.continuous_sqrt.continuousAt.inv₀ (hRoot.symm ▸ hσ.ne')
  have hRecip : TendstoInMeasure μ (fun n ω => (Real.sqrt (variance n ω))⁻¹) atTop
      (fun _ => σ⁻¹) := by
    simpa only [hRoot] using tendstoInMeasure_continuousAt_const hVariance hInv
  let accept := fun n => {ω | scale n * (estimate n ω - θ) / Real.sqrt (variance n ω) ∈
    Icc (-normalCutoff α) (normalCutoff α)}
  let cover := fun n => {ω | θ ∈ normalContrastInterval (estimate n ω) (variance n ω) (scale n) α}
  let bad := fun n => {ω | variance n ω ≤ 0}
  have hAccept : Tendsto (fun n => μ.real (accept n)) atTop (𝓝 (1 - α)) := by
    rw [← gaussianReal_normalCutoff hα₀ hα₁]
    exact studentized_contrast_coverage estimate (fun n ω => Real.sqrt (variance n ω))
      scale θ hσ.ne' hEstimate hRecip
      (fun n => ((Real.continuous_sqrt.measurable.comp (hMeasVar n)).inv).aemeasurable)
      hZ (normalCutoff α) (normalCutoff_pos hα₀ hα₁).le
  have hBad : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) :=
    tendsto_measureReal_nonpos_of_tendstoInMeasure (sq_pos_of_pos hσ) hVariance
  have hUpper : Tendsto (fun n => μ.real (accept n) + μ.real (bad n)) atTop (𝓝 (1 - α)) := by
    simpa only [add_zero] using hAccept.add hBad
  change Tendsto (fun n => μ.real (cover n)) atTop (𝓝 (1 - α))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hAccept hUpper ?_ ?_
  · filter_upwards [hScale] with n hn
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω hω
    change θ ∈ normalContrastInterval _ _ _ _
    by_cases hv : 0 < variance n ω
    · exact (mem_normalContrastInterval_iff hv hn).mpr hω
    · simp [normalContrastInterval, hv]
  · filter_upwards [hScale] with n hn
    refine (measureReal_mono (s₂ := accept n ∪ bad n) ?_ (measure_ne_top μ _)).trans
      (measureReal_union_le _ _)
    intro ω hω
    change θ ∈ normalContrastInterval _ _ _ _ at hω
    by_cases hv : 0 < variance n ω
    · exact Or.inl ((mem_normalContrastInterval_iff hv hn).mp hω)
    · exact Or.inr (le_of_not_gt hv)

end Econometrics.Statistics
