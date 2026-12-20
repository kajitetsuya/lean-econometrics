module

public import Econometrics.Statistics.Sampling.TrainingCells
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Econometrics.Inference.QuasiLikelihood
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Feasible inference when learned scores recover their oracle scores

In a finite-support application every nuisance cell can be recovered once its
training sample contains a witness. Finite-sample score recovery holds off an event
of vanishing probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open scoped Topology ProbabilityTheory BigOperators

namespace Econometrics.Estimation.ScoreRecovery

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The confidence set from the mean and empirical centered score variance. -/
noncomputable def scoreConfidenceSet (learned : ℕ → Ω → ℕ → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  let X (k : ℕ) (x : Ω) := learned n x k
  {θ | Real.sqrt n * (locationMean X n ω - θ) /
    Real.sqrt (locationFittedScoreVariance X n ω) ∈ Set.Icc (-c) c}

omit [MeasurableSpace Ω] in
/-- For a positive sample size and positive fitted variance the confidence set
is the usual closed interval with the fitted standard error. -/
theorem scoreConfidenceSet_eq_interval (learned : ℕ → Ω → ℕ → ℝ)
    (c : ℝ) (n : ℕ) (hn : 0 < n) (ω : Ω)
    (hv : 0 < locationFittedScoreVariance (fun k x => learned n x k) n ω) :
    scoreConfidenceSet learned c n ω =
      locationSandwichInterval (fun k x => learned n x k) c n ω := by
  let X (k : ℕ) (x : Ω) := learned n x k
  let m := locationMean X n ω
  let s := Real.sqrt (locationFittedScoreVariance X n ω)
  have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  ext θ
  change (-c ≤ Real.sqrt n * (m - θ) / s ∧ Real.sqrt n * (m - θ) / s ≤ c) ↔
    (m - c * s / Real.sqrt n ≤ θ ∧ θ ≤ m + c * s / Real.sqrt n)
  rw [le_div_iff₀ hs, div_le_iff₀ hs, mul_comm (Real.sqrt n), ← div_le_iff₀ hp, ← le_div_iff₀ hp]
  rw [neg_mul, neg_div]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem mean_measurable {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    Measurable (locationMean Y n) := by
  unfold locationMean
  fun_prop

private theorem variance_measurable {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    Measurable (locationFittedScoreVariance Y n) := by
  unfold locationFittedScoreVariance
  exact mean_measurable (fun k => ((hY k).sub (mean_measurable hY n)).pow_const 2) n

omit [MeasurableSpace Ω] in
private theorem fittedVariance_eq (Y : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    locationFittedScoreVariance Y n ω =
      locationMean (fun k x => (Y k x - θ)^2) n ω - (locationMean Y n ω - θ)^2 := by
  let y := locationMean Y n ω
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : (∑ k ∈ Finset.range n, Y k ω) = n * y := by
    unfold y locationMean
    field_simp
  unfold locationFittedScoreVariance
  change (∑ k ∈ Finset.range n, (Y k ω - y)^2) / (n : ℝ) =
    (∑ k ∈ Finset.range n, (Y k ω - θ)^2) / (n : ℝ) - (y - θ)^2
  have hExpand (a : ℝ) : (∑ k ∈ Finset.range n, (Y k ω - a)^2) =
      (∑ k ∈ Finset.range n, Y k ω ^ 2) - 2 * a * (∑ k ∈ Finset.range n, Y k ω) +
        (n : ℝ) * a^2 := by
    calc
      _ = ∑ k ∈ Finset.range n, (Y k ω ^ 2 - (2 * a) * Y k ω + a^2) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, nsmul_eq_mul]
  rw [hExpand y, hExpand θ, hsum]
  field_simp
  ring

omit [MeasurableSpace Ω] in
private theorem normalized_mean (Y : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) :
    Real.sqrt n * (locationMean Y n ω - θ) =
      (Real.sqrt n)⁻¹ * ((∑ k ∈ Finset.range n, Y k ω) - n * θ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  unfold locationMean
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The i.i.d. oracle score gives feasible normal-limit inference even when the
learned scores can fail to match it on a rare training event. -/
theorem scoreConfidenceSet_coverage (learned : ℕ → Ω → ℕ → ℝ) (Y : ℕ → Ω → ℝ)
    (hLearned : ∀ n k, Measurable (fun ω => learned n ω k))
    (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y μ)
    (hlaw : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hLp : MemLp (Y 0) 2 μ) (θ : ℝ) (hθ : (∫ ω, Y 0 ω ∂μ) = θ)
    (σ : ℝ) (hσ : 0 < σ) (hVariance : Var[Y 0; μ] = σ ^ 2)
    (bad : ℕ → Set Ω) (hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0))
    (hEq : ∀ n ω, ω ∉ bad n → ∀ k < n, learned n ω k = Y k ω)
    (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | θ ∈ scoreConfidenceSet learned c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let X (n k : ℕ) (ω : Ω) := learned n ω k
  let mean (n : ℕ) (ω : Ω) := locationMean (X n) n ω
  let var (n : ℕ) (ω : Ω) := locationFittedScoreVariance (X n) n ω
  have hMean (n : ℕ) : Measurable (mean n) := mean_measurable (hLearned n) n
  have hVar (n : ℕ) : Measurable (var n) := variance_measurable (hLearned n) n
  have hEqMean (n : ℕ) (ω : Ω) (hω : ω ∉ bad n) : mean n ω = locationMean Y n ω := by
    unfold mean locationMean
    congr 1
    exact Finset.sum_congr rfl fun k hk => hEq n ω hω k (Finset.mem_range.mp hk)
  have hEqVar (n : ℕ) (ω : Ω) (hω : ω ∉ bad n) :
      var n ω = locationFittedScoreVariance Y n ω := by
    unfold var locationFittedScoreVariance locationMean
    change (∑ k ∈ Finset.range n, (X n k ω - mean n ω)^2) / (n : ℝ) =
      (∑ k ∈ Finset.range n, (Y k ω - locationMean Y n ω)^2) / (n : ℝ)
    rw [hEqMean n ω hω]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      have hh : X n k ω = Y k ω := hEq n ω hω k (Finset.mem_range.mp hk)
      rw [hh]
  have hMeanLLN : ∀ᵐ ω ∂μ, Tendsto (fun n => locationMean Y n ω) atTop (𝓝 θ) := by
    simpa only [locationMean,hθ] using strong_law_ae_real Y (hLp.integrable (by norm_num))
      (fun _ _ hij => hi.indepFun hij) hlaw
  let centeredSq (k : ℕ) (ω : Ω) := (Y k ω - θ)^2
  have hInt : Integrable (centeredSq 0) μ := (hLp.sub (memLp_const _)).integrable_sq
  have hfun : Measurable (fun y : ℝ => (y - θ)^2) := by fun_prop
  have hSqMean : (∫ ω, centeredSq 0 ω ∂μ) = σ^2 := by
    simpa only [centeredSq,hθ] using (variance_eq_integral (hY 0).aemeasurable).symm.trans hVariance
  have hSqLLN : ∀ᵐ ω ∂μ, Tendsto (fun n => locationMean centeredSq n ω) atTop (𝓝 (σ^2)) := by
    have hiSq : iIndepFun centeredSq μ := hi.comp (fun _ y => (y - θ)^2) (fun _ => hfun)
    have hLawSq (k : ℕ) : IdentDistrib (centeredSq k) (centeredSq 0) μ μ := (hlaw k).comp hfun
    simpa only [locationMean, hSqMean] using strong_law_ae_real centeredSq hInt
      (fun _ _ hij => hiSq.indepFun hij) hLawSq
  have hOracleVar : ∀ᵐ ω ∂μ, Tendsto (fun n => locationFittedScoreVariance Y n ω) atTop (𝓝 (σ^2)) := by
    filter_upwards [hMeanLLN,hSqLLN] with ω hm hs
    have hz : Tendsto (fun n => (locationMean Y n ω - θ)^2) atTop (𝓝 0) := by
      simpa using (hm.sub_const θ).pow 2
    have ht : Tendsto (fun n => locationMean centeredSq n ω - (locationMean Y n ω - θ)^2)
        atTop (𝓝 (σ^2)) := by simpa only [sub_zero] using hs.sub hz
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (fittedVariance_eq Y θ n hn.ne' ω).symm
  have hv : TendstoInMeasure μ (fun n ω => locationFittedScoreVariance Y n ω) atTop (fun _ => σ^2) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (variance_measurable hY n).aestronglyMeasurable) hOracleVar
  have hvDiff := tendstoInMeasure_sub_of_equal_outside var (locationFittedScoreVariance Y)
    (fun _ => 1) bad hBad hEqVar
  have hV : TendstoInMeasure μ var atTop (fun _ => σ^2) := by
    let f (p : ℝ × ℝ) := p.1 + p.2
    have hf : Continuous f := continuous_fst.add continuous_snd
    have h := tendstoInMeasure_continuousAt_const (f := f) (tendstoInMeasure_prod_const hvDiff hv) hf.continuousAt
    simpa only [f, one_mul, sub_add_cancel, zero_add] using h
  have hLim : HasLaw (fun z : ℝ => σ * z) (gaussianReal 0 Var[Y 0; μ].toNNReal)
      (gaussianReal 0 1) := by
    rw [hVariance]
    have hs : NNReal.mk (σ^2) (sq_nonneg σ) = (σ^2).toNNReal := by ext; simp [sq_nonneg]
    simpa [hs] using gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) σ
  have hCLT : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (locationMean Y n ω - θ)) atTop
      (fun z : ℝ => σ * z) (fun _ => μ) (gaussianReal 0 1) := by
    simpa only [normalized_mean, hθ] using tendstoInDistribution_inv_sqrt_mul_sum_sub hLim hLp hi hlaw
  have hDiff := tendstoInMeasure_sub_of_equal_outside mean (locationMean Y)
    (fun n => Real.sqrt n) bad hBad hEqMean
  have hActual : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (mean n ω - θ)) atTop
      (fun z : ℝ => σ * z) (fun _ => μ) (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hCLT ?_ (fun n => ?_)
    · convert hDiff using 1
      funext n ω
      simp only [Pi.sub_apply]
      ring
    · have hm := hMean n
      exact (measurable_const.mul (hm.sub measurable_const)).aemeasurable
  have hRoot : Real.sqrt (σ^2) = σ := Real.sqrt_sq hσ.le
  have hInv : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) (σ^2) :=
    Real.continuous_sqrt.continuousAt.inv₀ (by rw [hRoot]; exact hσ.ne')
  have hse : TendstoInMeasure μ (fun n ω => (Real.sqrt (var n ω))⁻¹) atTop (fun _ => σ⁻¹) := by
    simpa only [hRoot] using tendstoInMeasure_continuousAt_const (f := fun x => (Real.sqrt x)⁻¹) hV hInv
  exact studentized_contrast_coverage mean (fun n ω => Real.sqrt (var n ω))
    (fun n => Real.sqrt n) θ hσ.ne' hActual hse
    (fun n => ((Real.continuous_sqrt.measurable.comp (hVar n)).inv).aemeasurable)
    (HasLaw.id (μ := gaussianReal 0 1)) c hc

end Econometrics.Estimation.ScoreRecovery
