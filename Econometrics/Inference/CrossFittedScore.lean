module

public import Econometrics.Statistics.Sampling.HeldOutScores
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inference after cross-fitted score replacement

The affine score theorem consumes a population Jacobian limit, an oracle score
limit and a negligible learned-score replacement. The fitted score variance
can be checked by the empirical squared-error criterion below.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Topology BigOperators

namespace Econometrics.Estimation.CrossFitted

/-- The empirical second moment on a sample indexed by its actual size. -/
noncomputable def secondMoment (n : ℕ) (s : ℕ → ℝ) : ℝ := (∑ j ∈ Finset.range n, s j ^ 2) / n

/-- Difference of second moments decomposed into a quadratic error and a paired
cross term. -/
theorem secondMoment_sub (n : ℕ) (s t : ℕ → ℝ) :
    secondMoment n s - secondMoment n t =
      secondMoment n (fun i => s i - t i) +
      2 * ((∑ i ∈ Finset.range n, (s i - t i) * t i) / n) := by
  unfold secondMoment
  have hSum : (∑ i ∈ Finset.range n, s i ^ 2) =
      (∑ i ∈ Finset.range n, (s i - t i) ^ 2) +
      2 * (∑ i ∈ Finset.range n, (s i - t i) * t i) +
      (∑ i ∈ Finset.range n, t i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum]
  ring

private theorem abs_samplePair_le (n : ℕ) (f g : ℕ → ℝ) :
    |(∑ i ∈ Finset.range n, f i * g i) / n| ≤
      Real.sqrt (secondMoment n f) * Real.sqrt (secondMoment n g) := by
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hf : 0 ≤ ∑ i ∈ Finset.range n, f i ^ 2 := by positivity
  have hg : 0 ≤ ∑ i ∈ Finset.range n, g i ^ 2 := by positivity
  calc
    _ ≤ (∑ i ∈ Finset.range n, |f i| * |g i|) / n := by
      rw [abs_div, abs_of_nonneg hn₀]
      refine div_le_div_of_nonneg_right ?_ hn₀
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => f i * g i) (Finset.range n)
    _ ≤ (Real.sqrt (∑ i ∈ Finset.range n, f i ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range n, g i ^ 2)) / n := by
      refine div_le_div_of_nonneg_right ?_ hn₀
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n) (fun i => |f i|) (fun i => |g i|)
    _ = _ := by
      unfold secondMoment
      rw [Real.sqrt_div hf, Real.sqrt_div hg, div_mul_div_comm, ← pow_two, Real.sq_sqrt hn₀]

/-- Empirical L² closeness of score vectors controls the fitted second moment. -/
theorem abs_secondMoment_sub_le (n : ℕ) (s t : ℕ → ℝ) :
    |secondMoment n s - secondMoment n t| ≤
      secondMoment n (fun i => s i - t i) +
        2 * Real.sqrt (secondMoment n (fun i => s i - t i)) * Real.sqrt (secondMoment n t) := by
  rw [secondMoment_sub]
  have h : 0 ≤ secondMoment n (fun i => s i - t i) := by unfold secondMoment; positivity
  exact (abs_add_le _ _).trans (by
    rw [abs_of_nonneg h, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
    gcongr
    exact abs_samplePair_le n _ _)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
/-- A consistent oracle second moment together with empirical L² score
approximation yields a consistent fitted second moment. -/
theorem tendstoInMeasure_fittedSecondMoment
    (s t : ℕ → Ω → ℕ → ℝ) (v : ℝ)
    (hOracle : TendstoInMeasure μ (fun n ω => secondMoment n (t n ω)) atTop (fun _ => v))
    (hError : TendstoInMeasure μ (fun n ω => secondMoment n (fun i => s n ω i - t n ω i))
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => secondMoment n (s n ω)) atTop (fun _ => v) := by
  let u (n : ℕ) (ω : Ω) := secondMoment n (fun i => s n ω i - t n ω i)
  let w (n : ℕ) (ω : Ω) := secondMoment n (t n ω)
  let f (p : ℝ × ℝ) := p.1 + 2 * Real.sqrt p.1 * Real.sqrt p.2 + |p.2 - v|
  have hc : Continuous f := by unfold f; fun_prop
  have hu : TendstoInMeasure μ u atTop (fun _ => 0) := hError
  have hw : TendstoInMeasure μ w atTop (fun _ => v) := hOracle
  have h := tendstoInMeasure_continuousAt_const (f := f) (tendstoInMeasure_prod_const hu hw) hc.continuousAt
  have he : f (0, v) = 0 := by simp [f]
  rw [he] at h
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp h ε hε) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ dist (secondMoment n (s n ω)) v at hω
  change ε ≤ dist (f (u n ω, w n ω)) 0
  rw [Real.dist_eq] at *
  have hDist := abs_sub_le (secondMoment n (s n ω)) (w n ω) v
  apply hω.trans (hDist.trans ?_)
  rw [sub_zero]
  exact (add_le_add (abs_secondMoment_sub_le n (s n ω) (t n ω)) le_rfl).trans (le_abs_self _)

/-- The fitted coefficient from an affine score after fold aggregation. -/
noncomputable def affineEstimate (numerator jacobian : ℝ) : ℝ := numerator / jacobian

/-- The affine estimator has the oracle score limit divided by the population
Jacobian. A zero empirical Jacobian occurs with vanishing probability. -/
theorem affineEstimate_limit
    (numerator jacobian oracle : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (θ J : ℝ)
    (hJ : J ≠ 0) (Z : Ω' → ℝ)
    (hOracle : TendstoInDistribution oracle atTop Z (fun _ => μ) ν)
    (hR : TendstoInMeasure μ
       (fun n ω => scale n * (numerator n ω - θ * jacobian n ω) - oracle n ω)
       atTop (fun _ => 0))
    (hJac : TendstoInMeasure μ jacobian atTop (fun _ => J))
    (hNumM : ∀ n, AEMeasurable (numerator n) μ) (hJacM : ∀ n, AEMeasurable (jacobian n) μ) :
    TendstoInDistribution (fun n ω => scale n * (affineEstimate (numerator n ω) (jacobian n ω) - θ))
      atTop (fun ω => Z ω / J) (fun _ => μ) ν := by
  let fitted (n : ℕ) (ω : Ω) := scale n * (numerator n ω - θ * jacobian n ω)
  have hF (n : ℕ) : AEMeasurable (fitted n) μ := by
    unfold fitted
    have ha := hNumM n
    have hb := hJacM n
    fun_prop
  have hFit := tendstoInDistribution_of_tendstoInMeasure_sub fitted Z hOracle hR hF
  have hInv := tendstoInMeasure_continuousAt_const (f := fun x : ℝ => x⁻¹) hJac
    (continuousAt_inv₀ hJ)
  let result (n : ℕ) (ω : Ω) := fitted n ω * (jacobian n ω)⁻¹
  have hr : TendstoInDistribution result atTop (fun ω => Z ω / J) (fun _ => μ) ν := by
    simpa only [div_eq_mul_inv, result] using hFit.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hInv (fun n => (hJacM n).inv)
  let est (n : ℕ) (ω : Ω) := scale n * (affineEstimate (numerator n ω) (jacobian n ω) - θ)
  have he (n : ℕ) : AEMeasurable (est n) μ := by
    unfold est affineEstimate
    have ha := hNumM n
    have hb := hJacM n
    fun_prop
  refine tendstoInDistribution_of_tendstoInMeasure_sub est _ hr ?_ he
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hJac |J| (abs_pos.mpr hJ)) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  change |J| ≤ dist (jacobian n ω) J
  by_cases hz : jacobian n ω = 0
  · simp [hz, Real.dist_eq]
  · have hEq : est n ω = result n ω := by
      unfold est result affineEstimate fitted
      field_simp
    change ε ≤ dist (est n ω - result n ω) 0 at hω
    simp [hEq, hε.not_ge] at hω

/-- Inversion of the fitted affine score after influence standardization. -/
noncomputable def affineConfidenceSet (estimate fittedVariance scale c : ℝ) : Set ℝ :=
  {θ | scale * (estimate - θ) / Real.sqrt fittedVariance ∈ Set.Icc (-c) c}

/-- Feasible pointwise coverage for a cross-fitted affine score follows from
oracle approximation, Jacobian consistency, and empirical L² consistency of its
fitted influence observations. -/
theorem affineConfidenceSet_coverage
    (numerator jacobian oracle : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (θ J σ : ℝ)
    (hJ : J ≠ 0) (hσ : 0 < σ) (Z : Ω' → ℝ)
    (hLaw : HasLaw Z (gaussianReal 0 1) ν)
    (hOracle : TendstoInDistribution oracle atTop (fun ω => J * (σ * Z ω)) (fun _ => μ) ν)
    (hR : TendstoInMeasure μ (fun n ω => scale n * (numerator n ω - θ * jacobian n ω) - oracle n ω)
      atTop (fun _ => 0))
    (hJac : TendstoInMeasure μ jacobian atTop (fun _ => J))
    (hNumM : ∀ n, AEMeasurable (numerator n) μ) (hJacM : ∀ n, AEMeasurable (jacobian n) μ)
    (s t : ℕ → Ω → ℕ → ℝ)
    (hSecond : TendstoInMeasure μ (fun n ω => secondMoment n (t n ω)) atTop (fun _ => σ ^ 2))
    (hError : TendstoInMeasure μ (fun n ω => secondMoment n (fun i => s n ω i - t n ω i))
      atTop (fun _ => 0))
    (hMeasSecond : ∀ n, AEMeasurable (fun ω => secondMoment n (s n ω)) μ)
    (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | θ ∈ affineConfidenceSet
      (affineEstimate (numerator n ω) (jacobian n ω)) (secondMoment n (s n ω)) (scale n) c})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let estimate (n : ℕ) (ω : Ω) := affineEstimate (numerator n ω) (jacobian n ω)
  let se (n : ℕ) (ω : Ω) := Real.sqrt (secondMoment n (s n ω))
  have hLimit : TendstoInDistribution (fun n ω => scale n * (estimate n ω - θ)) atTop
      (fun ω => σ * Z ω) (fun _ => μ) ν := by
    simpa only [estimate, mul_div_cancel_left₀ _ hJ] using
      affineEstimate_limit numerator jacobian oracle scale θ J hJ _ hOracle hR hJac hNumM hJacM
  have htVar := tendstoInMeasure_fittedSecondMoment s t _ hSecond hError
  have hsqrt : Real.sqrt (σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have hInv : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) (σ ^ 2) :=
    Real.continuous_sqrt.continuousAt.inv₀ (by rw [hsqrt]; exact hσ.ne')
  have hse : TendstoInMeasure μ (fun n ω => (se n ω)⁻¹) atTop (fun _ => σ⁻¹) := by
    simpa only [se, hsqrt] using tendstoInMeasure_continuousAt_const (f := fun x => (Real.sqrt x)⁻¹) htVar hInv
  have hm (n : ℕ) : AEMeasurable (fun ω => (se n ω)⁻¹) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable (hMeasSecond n)).inv
  exact studentized_contrast_coverage estimate se scale θ hσ.ne' hLimit hse hm hLaw c hc

end Econometrics.Estimation.CrossFitted
