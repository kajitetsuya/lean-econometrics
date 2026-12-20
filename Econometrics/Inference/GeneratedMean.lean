module

public import Econometrics.Estimation.TwoStep
public import Econometrics.Inference.QuasiLikelihood
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A generated-mean example

The fitted target is the mean of Y minus the squared first-step mean of X.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open scoped Topology ProbabilityTheory BigOperators

namespace Econometrics.Estimation.TwoStep

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each covariance entry of the corrected vector influence includes both cross
covariances between target and first-step contributions. -/
theorem covariance_corrected_entries {I : Type*} (direct correction : Ω → I → ℝ)
    (hd : ∀ i, MemLp (fun ω => direct ω i) 2 μ)
    (hc : ∀ i, MemLp (fun ω => correction ω i) 2 μ) (i j : I) :
    cov[(fun ω => direct ω i + correction ω i), (fun ω => direct ω j + correction ω j); μ] =
      cov[(fun ω => direct ω i), (fun ω => direct ω j); μ] +
        cov[(fun ω => direct ω i), (fun ω => correction ω j); μ] +
        cov[(fun ω => correction ω i), (fun ω => direct ω j); μ] +
        cov[(fun ω => correction ω i), (fun ω => correction ω j); μ] := by
  change cov[(fun ω => direct ω i) + (fun ω => correction ω i),
    (fun ω => direct ω j) + (fun ω => correction ω j); μ] = _
  rw [covariance_add_left (hd i) (hc i) ((hd j).add (hc j)),
    covariance_add_right (hd i) (hd j) (hc j),
    covariance_add_right (hc i) (hd j) (hc j)]
  ring

/-- Covariance of a scalar corrected influence, with both cross terms visible. -/
theorem variance_sub_slope (X Y : Ω → ℝ) (a : ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω => Y ω - a * X ω; μ] =
      Var[Y; μ] + a ^ 2 * Var[X; μ] - a * cov[Y, X; μ] - a * cov[X, Y; μ] := by
  have hAX : MemLp (fun ω => a * X ω) 2 μ := hX.const_mul a
  have hD : AEMeasurable (fun ω => Y ω - a * X ω) μ := (hY.sub hAX).aemeasurable
  rw [← covariance_self hD, covariance_fun_sub_fun_sub hY hAX hY hAX,
    covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_self hX.aemeasurable, covariance_self hY.aemeasurable]
  ring

/-- The feasible variance formula uses the covariance of paired scores. -/
def pairedVariance (a vX vY cYX cXY : ℝ) : ℝ :=
  vY + a ^ 2 * vX - a * cYX - a * cXY

omit [IsProbabilityMeasure μ] in
/-- The plug-in formula is consistent when its paired covariance inputs are consistent. -/
theorem tendstoInMeasure_pairedVariance
    (x : ℕ → Ω → ℝ × ℝ × ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ)
    (h : TendstoInMeasure μ x atTop (fun _ => v)) :
    TendstoInMeasure μ (fun n ω => pairedVariance (x n ω).1 (x n ω).2.1 (x n ω).2.2.1
      (x n ω).2.2.2.1 (x n ω).2.2.2.2) atTop
      (fun _ => pairedVariance v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  let f (z : ℝ × ℝ × ℝ × ℝ × ℝ) := pairedVariance z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hf : Continuous f := by unfold f pairedVariance; fun_prop
  exact tendstoInMeasure_continuousAt_const (f := f) h hf.continuousAt

/-- The generated-mean estimator uses only X and Y observations. -/
noncomputable def generatedEstimate (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  locationMean Y n ω - locationMean X n ω ^ 2

/-- The observed empirical second moment of the centered fitted influence. -/
noncomputable def generatedVariance (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  locationMean (fun k x =>
    ((Y k x - locationMean Y n x) - 2 * locationMean X n x * (X k x - locationMean X n x)) ^ 2)
    n ω

omit [MeasurableSpace Ω] in
/-- The exact generated-mean expansion, with its quadratic first-step remainder. -/
theorem generatedEstimate_sub (X Y : ℕ → Ω → ℝ) (a b : ℝ) (n : ℕ) (ω : Ω) :
    generatedEstimate X Y n ω - (b - a ^ 2) =
      (locationMean Y n ω - b) - 2 * a * (locationMean X n ω - a) -
        (locationMean X n ω - a) ^ 2 := by
  unfold generatedEstimate
  ring

section WorkedModel

variable (U : ℕ → Ω → ℝ)

/-- A worked data law with a nonzero paired-score covariance. -/
def generatedX (a : ℝ) (k : ℕ) (ω : Ω) : ℝ := a + U k ω

/-- The second-step outcome shares the same innovation as the first step. -/
def generatedY (k : ℕ) (ω : Ω) : ℝ := 3 * U k ω

omit [MeasurableSpace Ω] in
private theorem mean_X (a : ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    locationMean (generatedX U a) n ω = a + locationMean U n ω := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold locationMean generatedX
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_div]
  rw [mul_div_cancel_left₀ a h]

omit [MeasurableSpace Ω] in
private theorem mean_Y (n : ℕ) (ω : Ω) :
    locationMean (generatedY U) n ω = 3 * locationMean U n ω := by
  unfold locationMean generatedY
  rw [← Finset.mul_sum, mul_div_assoc]

omit [MeasurableSpace Ω] in
/-- In the worked law the feasible estimator uses the sample first-step derivative. -/
theorem generatedVariance_model (a : ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    generatedVariance (generatedX U a) (generatedY U) n ω =
      (3 - 2 * (a + locationMean U n ω)) ^ 2 * locationFittedScoreVariance U n ω := by
  unfold generatedVariance locationFittedScoreVariance
  rw [show
    (fun k x => ((generatedY U k x - locationMean (generatedY U) n x) -
      2 * locationMean (generatedX U a) n x * (generatedX U a k x - locationMean (generatedX U a) n x)) ^ 2) =
      (fun k x => (3 - 2 * (a + locationMean U n x)) ^ 2 * (U k x - locationMean U n x) ^ 2) from
        funext fun k => funext fun x => by rw [mean_X U a n hn x, mean_Y U n x]; unfold generatedX generatedY; ring]
  unfold locationMean
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The oracle, paired, and corrected variance calculations for the correlated law. -/
theorem generatedModel_covariances (hLaw : HasLaw (U 0) (gaussianReal 0 4) μ) :
    Var[generatedY U 0; μ] = 36 ∧
      cov[generatedY U 0, U 0; μ] = 12 ∧
      Var[fun ω => generatedY U 0 ω - 2 * U 0 ω; μ] = 4 := by
  have hV : Var[U 0; μ] = 4 := by
    simpa only [sub_zero] using locationScore_variance hLaw
  have hc := covariance_self hLaw.aemeasurable
  unfold generatedY
  refine ⟨by rw [variance_const_mul, hV]; norm_num, ?_, ?_⟩
  · rw [covariance_const_mul_left, hc, hV]; norm_num
  · have he : (fun ω => 3 * U 0 ω - 2 * U 0 ω) = U 0 := by funext ω; ring
    rwa [he]

variable {U}

/-- The plug-in variance converges to four when the first-step population mean is one. -/
theorem generatedVariance_tendsto_ae (hIndep : iIndepFun U μ)
    (hLaw : ∀ k, HasLaw (U k) (gaussianReal 0 4) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => generatedVariance (generatedX U 1) (generatedY U) n ω)
      atTop (𝓝 4) := by
  have hIntegrable := (hLaw 0).integrable
    ((memLp_id_gaussianReal 2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 4)).integrable (by norm_num))
  have hMean₀ : (∫ ω, U 0 ω ∂μ) = 0 := by
    rw [(hLaw 0).integral_eq, integral_id_gaussianReal]
  have hMean : ∀ᵐ ω ∂μ, Tendsto (fun n => locationMean U n ω) atTop (𝓝 0) := by
    simpa only [locationMean, div_eq_mul_inv, smul_eq_mul, mul_comm, hMean₀] using
      strong_law_ae U hIntegrable (fun _ _ hij => hIndep.indepFun hij)
        (fun k => (hLaw k).identDistrib (hLaw 0))
  filter_upwards [hMean, locationFittedScoreVariance_tendsto_ae hIndep hLaw] with ω hm hv
  have hc : Tendsto (fun n => 3 - 2 * (1 + locationMean U n ω)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (3 : ℝ))).sub
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hm).const_mul 2)
    norm_num at ht
    exact ht
  have ht : Tendsto (fun n => (3 - 2 * (1 + locationMean U n ω)) ^ 2 *
      locationFittedScoreVariance U n ω) atTop (𝓝 4) := by simpa using (hc.pow 2).mul hv
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (generatedVariance_model U 1 n hn.ne' ω).symm

/-- The worked sample fits a target of negative one with limiting variance four. -/
theorem generatedEstimate_CLT (hX : ∀ k, Measurable (U k)) (hIndep : iIndepFun U μ)
    (hLaw : ∀ k, HasLaw (U k) (gaussianReal 0 4) μ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (generatedEstimate (generatedX U 1) (generatedY U) n ω - (-1))) atTop
      (fun z : ℝ => 2 * z) (fun _ => μ) (gaussianReal 0 1) := by
  have hc := misspecified_location_CLT hIndep hLaw
  have hm := misspecified_location_consistent hX hIndep hLaw
  have hprob := tendstoInMeasure_continuousAt_const (f := fun x : ℝ => 1 - x) hm
    (continuous_const.sub continuous_id).continuousAt
  have hMeas n : AEMeasurable (fun ω => 1 - locationMean U n ω) μ := by
    unfold locationMean
    fun_prop
  have ht := hc.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hprob hMeas
  have ht' : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      locationMean U n ω * (1 - locationMean U n ω)) atTop (fun z : ℝ => 2 * z)
      (fun _ => μ) (gaussianReal 0 1) := by simpa using ht
  refine ht'.congr (fun n => Filter.Eventually.of_forall fun ω => ?_) Filter.EventuallyEq.rfl
  cases n with
  | zero => simp
  | succ n =>
      dsimp only
      unfold generatedEstimate
      rw [mean_X U 1 (n + 1) (Nat.succ_ne_zero n) ω, mean_Y U]
      ring

/-- Confidence set computed by inverting the two-sided normalized fitted influence score. -/
noncomputable def generatedConfidenceSet (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (c : ℝ) : Set ℝ :=
  {b | Real.sqrt n * (generatedEstimate X Y n ω - b) /
    Real.sqrt (generatedVariance X Y n ω) ∈ Set.Icc (-c) c}

/-- Actual feasible coverage in the correlated i.i.d. model. -/
theorem generatedConfidenceSet_coverage (hX : ∀ k, Measurable (U k)) (hIndep : iIndepFun U μ)
    (hLaw : ∀ k, HasLaw (U k) (gaussianReal 0 4) μ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω |
      (-1 : ℝ) ∈ generatedConfidenceSet (generatedX U 1) (generatedY U) n ω c}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let se (n : ℕ) (ω : Ω) := Real.sqrt (generatedVariance (generatedX U 1) (generatedY U) n ω)
  have hMeas n : Measurable (fun ω => (se n ω)⁻¹) := by
    unfold se generatedVariance locationMean generatedX generatedY
    fun_prop
  have hprob : TendstoInMeasure μ (fun n ω => (se n ω)⁻¹) atTop (fun _ => (2 : ℝ)⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hMeas n).aestronglyMeasurable)
    filter_upwards [generatedVariance_tendsto_ae hIndep hLaw] with ω hω
    have h4 : Real.sqrt 4 = 2 := by
      convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1
      norm_num
    have h := hω.sqrt
    rw [h4] at h
    exact h.inv₀ (by norm_num)
  exact studentized_contrast_coverage _ se (fun n => Real.sqrt n) (-1)
    (by norm_num) (generatedEstimate_CLT hX hIndep hLaw) hprob
    (fun n => (hMeas n).aemeasurable) (HasLaw.id (μ := gaussianReal 0 1)) c hc

end WorkedModel
end Econometrics.Estimation.TwoStep
