module

public import Econometrics.Statistics.Sampling.GaussianProjection
public import Econometrics.Statistics.Sampling.FDistribution
public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The efficient GMM overidentification statistic and its chi-square null law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Module
open scoped RealInnerProductSpace Topology
open Econometrics.Statistics

namespace Econometrics.Inference.Overidentification

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The complement of the column space of the whitened derivative. -/
noncomputable def residualSpace (A : P →L[ℝ] E) : Submodule ℝ E := A.rangeᗮ

/-- A fitted residual satisfying the normal equation is the orthogonal projection
of the original vector onto the residual space. -/
theorem fitted_eq_projection [CompleteSpace P] (A : P →L[ℝ] E) (x : E) (δ : P)
    (h : A.adjoint (x + A δ) = 0) :
    x + A δ = (residualSpace A).starProjection x := by
  symm
  apply (residualSpace A).eq_starProjection_of_mem_orthogonal
  · change x + A δ ∈ A.rangeᗮ
    rw [A.orthogonal_range]
    exact h
  · simp [residualSpace]

/-- Full column rank leaves the difference of the moment and parameter dimensions. -/
theorem finrank_residualSpace (A : P →L[ℝ] E) (hA : Function.Injective A) :
    finrank ℝ (residualSpace A) = finrank ℝ E - finrank ℝ P := by
  have h := A.range.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA] at h
  change finrank ℝ P + finrank ℝ (residualSpace A) = finrank ℝ E at h
  omega

/-- In a just-identified system, the residual projection vanishes. -/
theorem projection_eq_zero_of_finrank_eq (A : P →L[ℝ] E) (hA : Function.Injective A)
    (h : finrank ℝ E = finrank ℝ P) (x : E) :
    (residualSpace A).starProjection x = 0 := by
  have hd : finrank ℝ (residualSpace A) = 0 := by rw [finrank_residualSpace A hA, h, Nat.sub_self]
  let := Module.finrank_zero_iff.mp hd
  exact congrArg Subtype.val (Subsingleton.elim ((residualSpace A).orthogonalProjectionOnto x) 0)

variable [MeasurableSpace E] [BorelSpace E]

/-- A centered Gaussian score becomes standard Gaussian under a linear covariance
whitening map. -/
theorem map_whitened_eq_stdGaussian (ν : Measure E) [IsGaussian ν] (B : E →L[ℝ] E)
    (hmean : (∫ x, x ∂ν) = 0)
    (hcov : ∀ u v, covarianceBilin ν (B.adjoint u) (B.adjoint v) = ⟪u, v⟫) :
    ν.map B = stdGaussian E := by
  apply IsGaussian.ext
  · change (∫ x, x ∂ν.map B) = ∫ x, x ∂stdGaussian E
    rw [B.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian]
    change B (∫ x, x ∂ν) = 0
    rw [hmean, map_zero]
  · ext u v
    rw [covarianceBilin_map (IsGaussian.memLp_id ν 2 (by simp)), covarianceBilin_stdGaussian,
      innerSL_apply_apply, hcov]

/-- The efficient GMM statistic formed from a scaled fitted moment and a feasible weight. -/
noncomputable def statistic (W : E →L[ℝ] E) (scaledMoment : E) : ℝ :=
  ⟪scaledMoment, W scaledMoment⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplying the GMM criterion at the fitted moment by the sample size is
equivalent to using the moment scaled by the square root of that size. -/
theorem statistic_scaled (n : ℕ) (W : E →L[ℝ] E) (moment : E) :
    statistic W (Real.sqrt n • moment) = (n : ℝ) * ⟪moment, W moment⟫ := by
  rw [statistic, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- With a joint score and scaled coefficient limit, the fitted-moment expansion
and the limit normal equation imply the chi-square limit for the feasible statistic.
The whitening factor is supplied through its covariance identity. -/
theorem tendstoInDistribution_statistic
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [MeasurableSpace (E →L[ℝ] E)]
    [BorelSpace (E →L[ℝ] E)] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : E ≃L[ℝ] E) (D : P →L[ℝ] E) (hD : Function.Injective D)
    {score fitted : ℕ → Ω → E} {coefficient : ℕ → Ω → P}
    {Z : Ω' → E} {T : Ω' → P} {W : ℕ → Ω → (E →L[ℝ] E)}
    (hjoint : TendstoInDistribution (fun n ω => (score n ω, coefficient n ω)) atTop
      (fun ω => (Z ω, T ω)) (fun _ => μ) ν)
    [IsGaussian (ν.map Z)]
    (hmean : (∫ x, x ∂ν.map Z) = 0)
    (hcov : ∀ u v, covarianceBilin (ν.map Z)
      ((B : E →L[ℝ] E).adjoint u) ((B : E →L[ℝ] E).adjoint v) = ⟪u, v⟫)
    (hfitted : ∀ n, AEMeasurable (fitted n) μ)
    (hlinear : TendstoInMeasure μ
      (fun n ω => fitted n ω - (score n ω + D (coefficient n ω))) atTop 0)
    (hnormal : ∀ᵐ ω ∂ν, ((B : E →L[ℝ] E).comp D).adjoint (B (Z ω + D (T ω))) = 0)
    (hW : TendstoInMeasure μ W atTop
      (fun _ => (B : E →L[ℝ] E).adjoint.comp B.toContinuousLinearMap))
    (hWm : ∀ n, AEMeasurable (W n) μ) :
    ∃ J : Ω' → ℝ,
      TendstoInDistribution (fun n ω => statistic (W n ω) (fitted n ω)) atTop
        J (fun _ => μ) ν ∧
      HasLaw J (centralChiSquare (finrank ℝ E - finrank ℝ P)) ν := by
  let A := B.toContinuousLinearMap.comp D
  let J := fun ω => ‖(residualSpace A).orthogonalProjectionOnto (B (Z ω))‖ ^ 2
  have hZ : AEMeasurable Z ν := hjoint.aemeasurable_limit.fst
  have hGaussian : HasLaw (fun ω => B (Z ω)) (stdGaussian E) ν := by
    refine ⟨B.continuous.measurable.comp_aemeasurable hZ, ?_⟩
    change ν.map ((B : E →L[ℝ] E) ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      B.toContinuousLinearMap.continuous.measurable.aemeasurable hZ,
      map_whitened_eq_stdGaussian (ν.map Z) _ hmean hcov]
  have hJ : HasLaw J (centralChiSquare (finrank ℝ E - finrank ℝ P)) ν := by
    have hp : Measurable (fun x => ‖(residualSpace A).orthogonalProjectionOnto x‖ ^ 2) := by
      fun_prop
    refine ⟨hp.comp_aemeasurable hGaussian.aemeasurable, ?_⟩
    change ν.map ((fun x => ‖(residualSpace A).orthogonalProjectionOnto x‖ ^ 2) ∘
      (fun ω => B (Z ω))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hGaussian.aemeasurable,
      hGaussian.map_eq, map_normSq_projection_stdGaussian,
      finrank_residualSpace A (B.injective.comp hD)]
  have hfit := hjoint.continuous_comp (g := fun p : E × P => p.1 + D p.2) (by fun_prop)
  have hfit' : TendstoInDistribution fitted atTop (fun ω => Z ω + D (T ω)) (fun _ => μ) ν :=
    tendstoInDistribution_of_tendstoInMeasure_sub fitted _ hfit hlinear hfitted
  have hstat := hfit'.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : E × (E →L[ℝ] E) => statistic p.2 p.1)
    (by unfold statistic; fun_prop) hW hWm
  refine ⟨J, hstat.congr (fun _ => EventuallyEq.rfl) ?_, hJ⟩
  filter_upwards [hnormal] with ω hω
  rw [statistic, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  have heq := fitted_eq_projection A (B (Z ω)) (T ω) (by simpa [A, map_add] using hω)
  simp only [map_add]
  change ‖B (Z ω) + A (T ω)‖ ^ 2 = _
  rw [heq]
  rfl

/-- With positive residual dimension, rejection at a central chi-square cutoff
has the calibrated limiting probability. -/
theorem tendsto_rejection_at_criticalValue
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {d : ℕ}
    (h : TendstoInDistribution J atTop Z (fun _ => μ) ν)
    (hZ : HasLaw Z (centralChiSquare (d + 1)) ν) {c α : ℝ}
    (hc : (centralChiSquare (d + 1)).real (Set.Ioi c) = α) :
    Tendsto (fun n => μ.real {ω | c < J n ω}) atTop (𝓝 α) := by
  have hb : (ν.map Z) (frontier (Set.Ioi c)) = 0 := by
    rw [hZ.map_eq, frontier_Ioi]
    exact centralChiSquare_singleton d c
  have ht := tendsto_measureReal_acceptance h measurableSet_Ioi hb
  have he : ν.real {ω | Z ω ∈ Set.Ioi c} = (centralChiSquare (d + 1)).real (Set.Ioi c) := by
    rw [← hZ.map_eq]
    exact (map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi).symm
  rwa [he, hc] at ht

theorem exists_chiSquare_criticalValue (d : ℕ) {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ c, (centralChiSquare (d + 1)).real (Set.Ioi c) = α :=
  exists_criticalValue_of_nullSingletonClass _ h₀ h₁

end Econometrics.Inference.Overidentification
