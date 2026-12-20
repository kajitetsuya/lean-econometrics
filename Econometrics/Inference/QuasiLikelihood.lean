module

public import Econometrics.Estimation.QuasiLikelihood
public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inference for misspecified Gaussian location

The working score derivative is minus one. Under i.i.d. Gaussian observations with variance
four, the feasible interval estimates the score variance from the fitted residuals.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Econometrics.Estimation

noncomputable section

/-- No working unit-variance Gaussian law equals the actual variance-four law. -/
theorem gaussianLocation_misspecified (θ b : ℝ) : gaussianReal θ 4 ≠ gaussianReal b 1 := by
  intro h
  have hVar : Var[(id : ℝ → ℝ); gaussianReal θ 4] =
      Var[(id : ℝ → ℝ); gaussianReal b 1] := by rw [h]
  norm_num [variance_id_gaussianReal] at hVar

variable {Ω : Type*}

/-- Empirical variance of the score at the fitted location. -/
def locationFittedScoreVariance (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  locationMean (fun k ω => (X k ω - locationMean X n ω) ^ 2) n ω

/-- Empirical negative derivative of the working score, evaluated at the fit. -/
def locationFittedCurvature (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  locationMean (fun k ω => -deriv (fun b => X k ω - b) (locationMean X n ω)) n ω

/-- Working curvature equals one at every positive sample size. -/
theorem locationFittedCurvature_eq_one (X : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    locationFittedCurvature X n ω = 1 := by
  have hDeriv (k : ℕ) :
      deriv (fun b => X k ω - b) (locationMean X n ω) = -1 :=
    (hasDerivAt_unitGaussianScore _ _).deriv
  unfold locationFittedCurvature locationMean
  simp_rw [locationMean] at hDeriv
  simp [hDeriv, Nat.cast_ne_zero.mpr hn]

/-- A feasible sandwich interval for the working unit-variance likelihood. A zero
estimated score variance gives a singleton interval. -/
def locationSandwichInterval (X : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  let m := locationMean X n ω
  let radius := c * Real.sqrt (locationFittedScoreVariance X n ω) / Real.sqrt n
  Set.Icc (m - radius) (m + radius)

/-- The interval radius uses the score standard deviation divided by the separately
estimated curvature and by the square root of sample size. -/
theorem locationSandwichInterval_eq_fittedCurvature (X : ℕ → Ω → ℝ) (c : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    let m := locationMean X n ω
    let radius :=
      c * Real.sqrt (locationFittedScoreVariance X n ω) /
        locationFittedCurvature X n ω / Real.sqrt n
    locationSandwichInterval X c n ω = Set.Icc (m - radius) (m + radius) := by
  simp [locationSandwichInterval, locationFittedCurvature_eq_one X n hn ω]

private theorem locationFittedScoreVariance_eq (X : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0)
    (ω : Ω) (θ : ℝ) :
    locationFittedScoreVariance X n ω =
      locationMean (fun k ω => (X k ω - θ) ^ 2) n ω - (locationMean X n ω - θ) ^ 2 := by
  let m := locationMean X n ω
  have hSum : ∑ k ∈ Finset.range n, X k ω = (n : ℝ) * m := by
    dsimp [m, locationMean]
    field_simp
  change locationMean (fun k ω => (X k ω - locationMean X n ω) ^ 2) n ω =
    locationMean (fun k ω => (X k ω - θ) ^ 2) n ω - (m - θ) ^ 2
  have hExpand (k : ℕ) :
      (X k ω - m) ^ 2 = (X k ω - θ) ^ 2 + (2 * (θ - m)) * X k ω + (m ^ 2 - θ ^ 2) := by ring
  change (∑ k ∈ Finset.range n, (X k ω - m) ^ 2) / n = _
  simp_rw [hExpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hSum]
  simp only [locationMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

private theorem normalized_locationMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (θ : ℝ) :
    Real.sqrt n * (locationMean X n ω - θ) =
      (Real.sqrt n)⁻¹ * ((∑ k ∈ Finset.range n, X k ω) - (n : ℝ) * θ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [locationMean]
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hRoot := Real.sqrt_pos.mpr hnR
    have hSq := Real.sq_sqrt hnR.le
    rw [locationMean_sub_eq_score X n hn ω θ]
    simp only [locationMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
    linear_combination ((∑ k ∈ Finset.range n, X k ω) - (n : ℝ) * θ) * hSq

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {θ : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem locationMean_measurable (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (locationMean X n) := by
  unfold locationMean
  fun_prop

omit [IsProbabilityMeasure μ] in
private theorem location_gaussianMean (hLaw : HasLaw (X 0) (gaussianReal θ 4) μ) :
    (∫ ω, X 0 ω ∂μ) = θ :=
  hLaw.integral_eq.trans integral_id_gaussianReal

omit [IsProbabilityMeasure μ] in
private theorem location_gaussianVar (hLaw : HasLaw (X 0) (gaussianReal θ 4) μ) :
    Var[X 0; μ] = 4 := by
  rw [← variance_id_map hLaw.aemeasurable, hLaw.map_eq, variance_id_gaussianReal]
  norm_num

/-- The working score at the pseudo-true location has actual variance four. -/
theorem locationScore_variance (hLaw : HasLaw (X 0) (gaussianReal θ 4) μ) :
    Var[(fun ω => X 0 ω - θ); μ] = 4 := by
  rw [variance_sub_const hLaw.aemeasurable.aestronglyMeasurable, location_gaussianVar hLaw]

omit [IsProbabilityMeasure μ] in
private theorem locationMean_tendsto_ae (hIndep : iIndepFun X μ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal θ 4) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => locationMean X n ω) atTop (𝓝 θ) := by
  have hInt := (hLaw 0).integrable
    ((memLp_id_gaussianReal 2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal θ 4)).integrable (by norm_num))
  simpa only [locationMean, div_eq_mul_inv, smul_eq_mul, mul_comm, location_gaussianMean (hLaw 0)]
    using strong_law_ae X hInt (fun _ _ hij => hIndep.indepFun hij)
      (fun k => (hLaw k).identDistrib (hLaw 0))

/-- The consistency result applies to the equivalent optimizer, with the sample mean LLN supplying
the uniform error and with zero optimization error. -/
theorem misspecified_location_consistent (hX : ∀ k, Measurable (X k)) (hIndep : iIndepFun X μ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal θ 4) μ) :
    TendstoInMeasure μ (locationMean X) atTop (fun _ => θ) := by
  refine tendstoInMeasure_location_quasiMLE (m := locationMean X) (R := fun _ _ => 0) θ
    ?_
    (tendstoInMeasure_of_tendsto_ae (fun n => (locationMean_measurable hX n).aestronglyMeasurable)
      (locationMean_tendsto_ae hIndep hLaw)) ?_
  · intro n
    exact ae_of_all _ fun ω => by simp [locationCriterion]
  · apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    simp [hε.not_ge]

/-- The score variance estimate converges almost surely under the actual data law. -/
theorem locationFittedScoreVariance_tendsto_ae (hIndep : iIndepFun X μ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal θ 4) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => locationFittedScoreVariance X n ω) atTop (𝓝 4) := by
  let Y (k : ℕ) (ω : Ω) := (X k ω - θ) ^ 2
  have hX : MemLp (X 0) 2 μ := (hLaw 0).memLp (memLp_id_gaussianReal 2)
  have hY : Integrable (Y 0) μ := (hX.sub (memLp_const θ)).integrable_sq
  have hMap : Measurable (fun x : ℝ => (x - θ) ^ 2) := by fun_prop
  have hYIndep : iIndepFun Y μ := hIndep.comp (fun _ x => (x - θ) ^ 2) (fun _ => hMap)
  have hYLaw (k : ℕ) : IdentDistrib (Y k) (Y 0) μ μ :=
    ((hLaw k).identDistrib (hLaw 0)).comp hMap
  have hYMean : (∫ ω, Y 0 ω ∂μ) = 4 := by
    simpa only [Y, location_gaussianMean (hLaw 0)] using
      (variance_eq_integral (hLaw 0).aemeasurable).symm.trans (location_gaussianVar (hLaw 0))
  have hYLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => locationMean Y n ω) atTop (𝓝 4) := by
    simpa only [locationMean, div_eq_mul_inv, smul_eq_mul, mul_comm, hYMean] using
      strong_law_ae Y hY (fun _ _ hij => hYIndep.indepFun hij) hYLaw
  filter_upwards [locationMean_tendsto_ae hIndep hLaw, hYLimit] with ω hMean hSecond
  have hCenter : Tendsto (fun n => locationMean X n ω - θ) atTop (𝓝 0) := by
    simpa only [sub_self] using hMean.sub_const θ
  have hVar : Tendsto (fun n => locationMean Y n ω - (locationMean X n ω - θ) ^ 2)
      atTop (𝓝 4) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hSecond.sub (hCenter.pow 2)
  apply hVar.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (locationFittedScoreVariance_eq X n hn.ne' ω θ).symm

/-- The score CLT implies the estimator limit with sandwich variance four. -/
theorem misspecified_location_CLT (hIndep : iIndepFun X μ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal θ 4) μ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (locationMean X n ω - θ))
      atTop (fun z : ℝ => 2 * z) (fun _ => μ) (gaussianReal 0 1) := by
  have hX : MemLp (X 0) 2 μ := (hLaw 0).memLp (memLp_id_gaussianReal 2)
  have hLimit : HasLaw (fun z : ℝ => 2 * z) (gaussianReal 0 Var[X 0; μ].toNNReal)
      (gaussianReal 0 1) := by
    rw [location_gaussianVar (hLaw 0)]
    have hFour : NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg _) = (4 : ℝ≥0) := by ext; norm_num
    simpa [hFour] using gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) 2
  simpa only [normalized_locationMean, location_gaussianMean (hLaw 0)] using
    tendstoInDistribution_inv_sqrt_mul_sum_sub hLimit hX hIndep
      (fun k => (hLaw k).identDistrib (hLaw 0))

/-- For the actual law, the closed feasible interval has limiting standard-normal
coverage at the user-specified symmetric cutoff. -/
theorem misspecified_location_coverage (hX : ∀ k, Measurable (X k)) (hIndep : iIndepFun X μ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal θ 4) μ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | θ ∈ locationSandwichInterval X c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  have hVarMeas (n : ℕ) : Measurable (locationFittedScoreVariance X n) := by
    unfold locationFittedScoreVariance
    exact locationMean_measurable (fun k =>
      ((hX k).sub (locationMean_measurable hX n)).pow_const 2) n
  have hVar := tendstoInMeasure_of_tendsto_ae (fun n : ℕ => (hVarMeas n).aestronglyMeasurable)
    (locationFittedScoreVariance_tendsto_ae hIndep hLaw)
  let limit (z : ℝ) : ℝ := |2 * z| - c * Real.sqrt 4
  have hLimitMeas : Measurable limit := by unfold limit; fun_prop
  have hLimit := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => |p.1| - c * Real.sqrt p.2) (by fun_prop)
    (misspecified_location_CLT hIndep hLaw) hVar (fun n => (hVarMeas n).aemeasurable)
  have hLimitEval (z : ℝ) : limit z = 2 * (|z| - c) := by
    unfold limit
    have hRoot : Real.sqrt 4 = 2 := by
      convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1
      norm_num
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hRoot]
    ring
  have hBoundary : ((gaussianReal 0 1).map limit) (frontier (Set.Iic (0 : ℝ))) = 0 := by
    apply measure_mono_null (frontier_Iic_subset 0)
    rw [Measure.map_apply hLimitMeas (measurableSet_singleton 0)]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by simp)
    refine measure_mono_null (t := ({-c, c} : Set ℝ)) ?_
      (((Set.finite_singleton c).insert (-c)).measure_zero _)
    intro z hz
    change limit z = 0 at hz
    rw [hLimitEval] at hz
    have hAbs : |z| = c := by linarith
    rcases abs_eq_abs.mp (hAbs.trans (abs_of_nonneg hc).symm) with h | h <;> simp [h]
  have hLimitEvent : {z | limit z ∈ Set.Iic (0 : ℝ)} = Set.Icc (-c) c := by
    ext z
    change limit z ≤ 0 ↔ z ∈ Set.Icc (-c) c
    rw [hLimitEval, Set.mem_Icc, ← abs_le]
    constructor <;> intro h <;> linarith
  have hCover := Econometrics.Statistics.tendsto_measureReal_acceptance
    hLimit measurableSet_Iic hBoundary
  change Tendsto _ atTop (𝓝 ((gaussianReal 0 1).real {z | limit z ∈ Set.Iic (0 : ℝ)})) at hCover
  rw [hLimitEvent] at hCover
  refine hCover.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  let m := locationMean X n ω
  let r := c * Real.sqrt (locationFittedScoreVariance X n ω)
  have hRoot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  change |Real.sqrt n * (m - θ)| - r ≤ 0 ↔
    m - r / Real.sqrt n ≤ θ ∧ θ ≤ m + r / Real.sqrt n
  rw [sub_nonpos, abs_mul, abs_of_pos hRoot, mul_comm (Real.sqrt n), ← le_div_iff₀ hRoot, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end

end Econometrics.Estimation
