module

public import Econometrics.Estimation.GMM
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# GMM covariance and efficient weighting
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology ProbabilityTheory

namespace Econometrics.Estimation.GMM

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- The covariance of the moment vector after applying a linear loading. -/
def sandwich (B : Matrix K I ℝ) (V : Matrix I I ℝ) : Matrix K K ℝ := B * V * Bᵀ

omit [DecidableEq I] in
/-- Applying the negative GMM loading to a Gaussian moment score gives the
Gaussian coefficient limit and its sandwich covariance. -/
theorem gaussian_error_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Matrix I K ℝ) (W : Matrix I I ℝ)
    (S : Ω → I → ℝ) (hS : HasGaussianLaw S μ) :
    HasGaussianLaw (fun ω => -(loading D W *ᵥ S ω)) μ ∧
      scoreCovariance μ (fun ω => -(loading D W *ᵥ S ω)) =
        sandwich (loading D W) (scoreCovariance μ S) := by
  simpa only [Matrix.neg_mulVec, Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, neg_neg, sandwich] using
    (gaussian_mulVec_hasCovariance (-loading D W) S hS)

/-- Inverse-covariance weighting gives the inverse information matrix. -/
theorem sandwich_optimal (D : Matrix I K ℝ) (V : Matrix I I ℝ)
    (hD : Function.Injective D.mulVec) (hV : V.PosDef) :
    sandwich (loading D V⁻¹) V = (normal D V⁻¹)⁻¹ := by
  let B := loading D V⁻¹
  have hN := normal_det_ne_zero D V⁻¹ hD hV.inv
  have hload : B * V = (normal D V⁻¹)⁻¹ * Dᵀ := by
    unfold B loading
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hV.det_pos.ne'),
      Matrix.mul_one]
  have hleft : B * D = 1 := loading_mul D V⁻¹ hN
  change (B * V) * Bᵀ = _
  rw [hload, Matrix.mul_assoc, ← Matrix.transpose_mul, hleft, Matrix.transpose_one, Matrix.mul_one]

/-- Every other left inverse has a positive-semidefinite covariance excess over the
inverse-covariance weighting. This includes every regular positive definite GMM weight. -/
theorem sandwich_sub_optimal_posSemidef (D : Matrix I K ℝ) (V : Matrix I I ℝ)
    (hD : Function.Injective D.mulVec) (hV : V.PosDef) (B : Matrix K I ℝ) (hB : B * D = 1) :
    (sandwich B V - sandwich (loading D V⁻¹) V).PosSemidef := by
  let B₀ := loading D V⁻¹
  let H := B - B₀
  have hN := normal_det_ne_zero D V⁻¹ hD hV.inv
  have hB₀ : B₀ * D = 1 := loading_mul D V⁻¹ hN
  have hHD : H * D = 0 := by
    unfold H
    rw [Matrix.sub_mul, hB, hB₀, sub_self]
  have hload : B₀ * V = (normal D V⁻¹)⁻¹ * Dᵀ := by
    unfold B₀ loading
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hV.det_pos.ne'),
      Matrix.mul_one]
  have hCross : B₀ * V * Hᵀ = 0 := by
    rw [hload, Matrix.mul_assoc, ← Matrix.transpose_mul, hHD, Matrix.transpose_zero, Matrix.mul_zero]
  have hVt : Vᵀ = V := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  have hCross' := congrArg Matrix.transpose hCross
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hVt, Matrix.transpose_zero, ← Matrix.mul_assoc] at hCross'
  have hb : B = H + B₀ := by simp [H]
  have hEq : sandwich B V - sandwich B₀ V = H * V * Hᵀ := by
    unfold sandwich
    rw [hb, Matrix.transpose_add]
    calc
      _ = H * V * Hᵀ + (B₀ * V * Hᵀ) + (H * V * B₀ᵀ) := by
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
      _ = _ := by rw [hCross, hCross', add_zero, add_zero]
  change (sandwich B V - sandwich B₀ V).PosSemidef
  rw [hEq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_assoc] using hV.posSemidef.conjTranspose_mul_mul_same Hᵀ

/-- Version stated directly for positive definite GMM weighting. -/
theorem sandwich_weighting_efficiency (D : Matrix I K ℝ) (W V : Matrix I I ℝ)
    (hD : Function.Injective D.mulVec) (hW : W.PosDef) (hV : V.PosDef) :
    (sandwich (loading D W) V - sandwich (loading D V⁻¹) V).PosSemidef :=
  sandwich_sub_optimal_posSemidef D V hD hV _ (loading_mul D W (normal_det_ne_zero D W hD hW))

omit [DecidableEq I] in
private theorem continuousAt_sandwich (D : Matrix I K ℝ) (W V : Matrix I I ℝ)
    (hN : (normal D W).det ≠ 0) :
    ContinuousAt (fun p : Matrix I K ℝ × Matrix I I ℝ × Matrix I I ℝ =>
      sandwich (loading p.1 p.2.1) p.2.2) (D,W,V) := by
  let N (p : Matrix I K ℝ × Matrix I I ℝ × Matrix I I ℝ) := normal p.1 p.2.1
  let B (p : Matrix I K ℝ × Matrix I I ℝ × Matrix I I ℝ) := loading p.1 p.2.1
  have hn : Continuous N := by unfold N normal; fun_prop
  have hi : ContinuousAt (fun p => (N p)⁻¹) (D, W, V) :=
    (continuousAt_inv_realMatrix (N (D,W,V)) hN).comp (f := N) hn.continuousAt
  have hmul : Continuous (fun p : Matrix K K ℝ × Matrix K I ℝ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hright : Continuous (fun p : Matrix I K ℝ × Matrix I I ℝ × Matrix I I ℝ => p.1ᵀ * p.2.1) := by
    fun_prop
  have hb : ContinuousAt B (D, W, V) := by
    change ContinuousAt (fun p => (N p)⁻¹ * (p.1ᵀ * p.2.1)) _
    exact hmul.continuousAt.comp
      (f := fun p => ((N p)⁻¹, p.1ᵀ * p.2.1)) (hi.prodMk hright.continuousAt)
  have hc : Continuous (fun p : Matrix K I ℝ × Matrix I I ℝ => sandwich p.1 p.2) := by
    unfold sandwich
    fun_prop
  have hv : Continuous (fun p : Matrix I K ℝ × Matrix I I ℝ × Matrix I I ℝ => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact hc.continuousAt.comp (f := fun p => (B p, p.2.2)) (hb.prodMk hv.continuousAt)

omit [DecidableEq I] in
/-- The plug-in sandwich is consistent under joint derivative, weight and score-covariance
consistency. Sample singularities are permitted by the total inverse. -/
theorem tendstoInMeasure_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Dₙ : ℕ → Ω → Matrix I K ℝ) (Wₙ Vₙ : ℕ → Ω → Matrix I I ℝ)
    (D : Matrix I K ℝ) (W V : Matrix I I ℝ) (hN : (normal D W).det ≠ 0)
    (h : TendstoInMeasure μ (fun n ω => (Dₙ n ω, Wₙ n ω, Vₙ n ω)) atTop
      (fun _ => (D, W, V))) :
    TendstoInMeasure μ (fun n ω => sandwich (loading (Dₙ n ω) (Wₙ n ω)) (Vₙ n ω))
      atTop (fun _ => sandwich (loading D W) V) := by
  let p (n : ℕ) (ω : Ω) := (Dₙ n ω, Wₙ n ω, Vₙ n ω)
  let f (v : Matrix I K ℝ × Matrix I I ℝ × Matrix I I ℝ) :=
    sandwich (loading v.1 v.2.1) v.2.2
  have hp : TendstoInMeasure μ p atTop (fun _ => (D,W,V)) := h
  have hf : ContinuousAt f (D,W,V) := continuousAt_sandwich D W V hN
  change TendstoInMeasure μ (fun n ω => f (p n ω)) atTop (fun _ => f (D,W,V))
  exact tendstoInMeasure_continuousAt_const (f := f) hp hf

/-- Variance of a finite linear contrast under a coefficient covariance matrix. -/
def contrastVariance (c : K → ℝ) (V : Matrix K K ℝ) : ℝ := c ⬝ᵥ (V *ᵥ c)

/-- The studentized confidence set for a contrast at a given normal cutoff. -/
noncomputable def contrastConfidenceSet (estimate c : K → ℝ) (V : Matrix K K ℝ)
    (scale cutoff : ℝ) : Set ℝ :=
  {t | scale * (c ⬝ᵥ estimate - t) / Real.sqrt (contrastVariance c V) ∈ Set.Icc (-cutoff) cutoff}

omit [DecidableEq K] in
/-- The variance of the scalar Gaussian contrast agrees with the sandwich quadratic form. -/
theorem variance_contrast {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : K → ℝ) (X : Ω → K → ℝ) (hX : HasGaussianLaw X μ) :
    Var[fun ω => c ⬝ᵥ X ω; μ] = contrastVariance c (scoreCovariance μ X) := by
  let C : Matrix (Fin 1) K ℝ := Matrix.of fun _ k => c k
  have hCov := congrFun (congrFun (gaussian_mulVec_hasCovariance C X hX).2 0) 0
  change cov[(fun ω => c ⬝ᵥ X ω), (fun ω => c ⬝ᵥ X ω); μ] = _ at hCov
  have hDot : Continuous (fun x : K → ℝ => c ⬝ᵥ x) := continuous_const.dotProduct continuous_id
  have hM : AEMeasurable (fun ω => c ⬝ᵥ X ω) μ :=
    hDot.measurable.comp_aemeasurable hX.aemeasurable
  rw [covariance_self hM] at hCov
  rw [hCov]
  simp only [contrastVariance, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    C, Matrix.of_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-! The covariance estimate can come directly from `tendstoInMeasure_sandwich`.
The next result is stated in terms of the fitted estimate and its limiting covariance. -/

omit [DecidableEq K] in
/-- A scalar contrast with a centered Gaussian coefficient limit and consistent
covariance estimate has Gaussian limiting acceptance probabilities. -/
theorem feasible_contrast_coverage
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (estimate : ℕ → Ω → K → ℝ) (β c : K → ℝ) (scale : ℕ → ℝ)
    (Vₙ : ℕ → Ω → Matrix K K ℝ) (Z : Ω' → K → ℝ)
    (hLimit : TendstoInDistribution (fun n ω => scale n • (estimate n ω - β))
      atTop Z (fun _ => μ) ν) (hG : HasGaussianLaw Z ν)
    (hCenter : (∫ ω, c ⬝ᵥ Z ω ∂ν) = 0)
    (hPos : 0 < contrastVariance c (scoreCovariance ν Z))
    (hCov : TendstoInMeasure μ Vₙ atTop (fun _ => scoreCovariance ν Z))
    (hmCov : ∀ n, AEMeasurable (Vₙ n) μ) (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun n => μ.real {ω | scale n * (c ⬝ᵥ estimate n ω - c ⬝ᵥ β) /
      Real.sqrt (contrastVariance c (Vₙ n ω)) ∈ Set.Icc (-q) q})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-q) q))) := by
  let L : (K → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => c ⬝ᵥ v
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun r x => dotProduct_smul _ _ _ }
  let σ := Real.sqrt (contrastVariance c (scoreCovariance ν Z))
  have hσ : 0 < σ := Real.sqrt_pos.2 hPos
  let X (ω : Ω') := L (Z ω)
  let Z₀ (ω : Ω') := X ω / σ
  let C : (K → ℝ) →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have hlaw : HasGaussianLaw Z₀ ν := by
    have hm := hG.map_fun (σ⁻¹ • C)
    change HasGaussianLaw (fun ω => σ⁻¹ * X ω) ν at hm
    simpa [Z₀, div_eq_mul_inv, mul_comm] using hm
  have hvar : Var[Z₀; ν] = 1 := by
    unfold Z₀ X
    change Var[fun ω => (c ⬝ᵥ Z ω) / σ; ν] = 1
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, variance_contrast c Z hG, inv_pow]
    have hs : σ ^ 2 = contrastVariance c (scoreCovariance ν Z) := Real.sq_sqrt hPos.le
    rw [hs, mul_inv_cancel₀ hPos.ne']
  have hmean : (∫ ω, Z₀ ω ∂ν) = 0 := by
    change (∫ ω, (c ⬝ᵥ Z ω) / σ ∂ν) = 0
    rw [integral_div, hCenter, zero_div]
  have hZ₀ : HasLaw Z₀ (gaussianReal 0 1) ν := by
    refine ⟨hlaw.aemeasurable, ?_⟩
    rw [hlaw.map_eq_gaussianReal, hmean, hvar]
    simp
  have hRescale (ω : Ω') : σ * Z₀ ω = X ω := mul_div_cancel₀ _ hσ.ne'
  have ht : TendstoInDistribution (fun n ω => scale n *
      (L (estimate n ω) - L β)) atTop (fun ω => σ * Z₀ ω) (fun _ => μ) ν := by
    simpa only [hRescale, map_smul, map_sub, smul_eq_mul, X] using
      tendstoInDistribution_linearContrast L hLimit
  have hContinuous : Continuous (contrastVariance c) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hse := tendstoInMeasure_continuousAt_const hCov
    (((Real.continuous_sqrt.comp hContinuous).continuousAt).inv₀ hσ.ne')
  have hmeas n : AEMeasurable
      (fun ω => (Real.sqrt (contrastVariance c (Vₙ n ω)))⁻¹) μ :=
    ((Real.continuous_sqrt.comp hContinuous).measurable.comp_aemeasurable (hmCov n)).inv
  exact studentized_contrast_coverage (fun n ω => L (estimate n ω))
    (fun n ω => Real.sqrt (contrastVariance c (Vₙ n ω))) scale (L β) hσ.ne' ht hse hmeas hZ₀ q hq

omit [DecidableEq I] in
/-- Plug-in GMM contrast coverage uses the fitted derivative, weight and score covariance
rather than taking the coefficient covariance as an input. -/
theorem plugin_contrast_coverage
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (estimate : ℕ → Ω → K → ℝ) (β c : K → ℝ) (scale : ℕ → ℝ)
    (Dₙ : ℕ → Ω → Matrix I K ℝ) (Wₙ Vₙ : ℕ → Ω → Matrix I I ℝ)
    (D : Matrix I K ℝ) (W : Matrix I I ℝ) (S : Ω' → I → ℝ)
    (hN : (normal D W).det ≠ 0) (hG : HasGaussianLaw S ν)
    (hLimit : TendstoInDistribution (fun n ω => scale n • (estimate n ω - β))
      atTop (fun ω => -(loading D W *ᵥ S ω)) (fun _ => μ) ν)
    (hCenter : (∫ ω, c ⬝ᵥ (-(loading D W *ᵥ S ω)) ∂ν) = 0)
    (hPos : 0 < contrastVariance c (sandwich (loading D W) (scoreCovariance ν S)))
    (h : TendstoInMeasure μ (fun n ω => (Dₙ n ω, Wₙ n ω, Vₙ n ω)) atTop
      (fun _ => (D, W, scoreCovariance ν S)))
    (hMeas : ∀ n, AEMeasurable
      (fun ω => sandwich (loading (Dₙ n ω) (Wₙ n ω)) (Vₙ n ω)) μ)
    (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun n => μ.real {ω | c ⬝ᵥ β ∈ contrastConfidenceSet (estimate n ω) c
      (sandwich (loading (Dₙ n ω) (Wₙ n ω)) (Vₙ n ω)) (scale n) q}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-q) q))) := by
  obtain ⟨hlaw, heq⟩ := gaussian_error_covariance D W S hG
  have ht := tendstoInMeasure_sandwich Dₙ Wₙ Vₙ D W (scoreCovariance ν S) hN h
  rw [← heq] at hPos ht
  exact feasible_contrast_coverage estimate β c scale _ _ hLimit hlaw hCenter hPos ht hMeas q hq

end Econometrics.Estimation.GMM
