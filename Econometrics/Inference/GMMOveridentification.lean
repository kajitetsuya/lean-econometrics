module

public import Econometrics.Estimation.GMM
public import Econometrics.Inference.Overidentification
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! The efficient overidentification test in the matrix conventions of the GMM estimator. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Module Matrix
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology
open Econometrics.Statistics Econometrics.Estimation.GMM

namespace Econometrics.Inference.Overidentification

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

local notation "MomentSpace" => EuclideanSpace ℝ I

omit [Fintype K] [DecidableEq K] in
/-- A factor of the efficient weight whitens a multivariate Gaussian with positive
definite covariance. -/
theorem covarianceBilin_whiten_inverse (V : Matrix I I ℝ) (hV : V.PosDef)
    (B : MomentSpace ≃L[ℝ] MomentSpace)
    (hB : Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) V⁻¹ = B.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap)
    (u v : MomentSpace) :
    covarianceBilin (multivariateGaussian 0 V)
      (B.toContinuousLinearMap.adjoint u) (B.toContinuousLinearMap.adjoint v) = ⟪u, v⟫ := by
  let C := Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) V
  let B' := B.toContinuousLinearMap
  have hinv : Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) V⁻¹ * C = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV.det_pos.ne'), map_one]
  have hi : Function.Injective B'.adjoint := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    obtain ⟨w, rfl⟩ := B.surjective z
    change ⟪x, B' w⟫ = ⟪y, B' w⟫
    rw [← B'.adjoint_inner_left, ← B'.adjoint_inner_left, h]
  have hwhite : B' (C (B'.adjoint v)) = v := by
    apply hi
    change (B'.adjoint.comp B') (C (B'.adjoint v)) = B'.adjoint v
    rw [← hB]
    have h := congrArg (fun T : MomentSpace →L[ℝ] MomentSpace => T (B'.adjoint v)) hinv
    exact h
  rw [covarianceBilin_multivariateGaussian hV.posSemidef, ← Matrix.inner_toEuclideanCLM,
    B'.adjoint_inner_left, hwhite]

section Whitening
open scoped MatrixOrder Matrix.Norms.L2Operator

omit [Fintype K] [DecidableEq K] in
/-- The positive square root of a nonsingular covariance inverse supplies an invertible
whitening factor. -/
theorem exists_whiteningFactor (V : Matrix I I ℝ) (hV : V.PosDef) :
    ∃ B : MomentSpace ≃L[ℝ] MomentSpace,
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) V⁻¹ =
        B.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap := by
  let S := CFC.sqrt V⁻¹
  let C := Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) S
  have hS : S * S = V⁻¹ := CFC.sqrt_mul_sqrt_self _ hV.inv.posSemidef.nonneg
  have hUnit : IsUnit S := by
    apply isUnit_mul_self_iff.mp
    rw [hS]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hV.inv.det_pos.ne')
  have hC : Function.Injective C.toLinearMap := by
    intro x y h
    apply (WithLp.equiv 2 (I → ℝ)).injective
    apply Matrix.mulVec_injective_iff_isUnit.mpr hUnit
    exact congrArg WithLp.ofLp h
  let B := (LinearEquiv.ofInjectiveEndo C.toLinearMap hC).toContinuousLinearEquiv
  have hsa : IsSelfAdjoint C := by
    exact (CFC.sqrt_nonneg V⁻¹).isSelfAdjoint.map (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ))
  refine ⟨B, ?_⟩
  change Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) V⁻¹ = C.adjoint.comp C
  rw [hsa.adjoint_eq, ← ContinuousLinearMap.mul_def, ← map_mul, hS]

end Whitening

private noncomputable def derivativeMap (D : Matrix I K ℝ) :
    EuclideanSpace ℝ K →L[ℝ] MomentSpace :=
  (Matrix.toEuclideanLin D).toContinuousLinearMap

private theorem adjoint_derivativeMap (D : Matrix I K ℝ) :
    (derivativeMap D).adjoint.toLinearMap = Matrix.toEuclideanLin Dᵀ := by
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  change (Matrix.toEuclideanLin D).adjoint = Matrix.toEuclideanLin Dᵀ
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toLin_conjTranspose (EuclideanSpace.basisFun K ℝ)
      (EuclideanSpace.basisFun I ℝ) D).symm

omit [DecidableEq I] in
private theorem loading_normal_eq (D : Matrix I K ℝ) (W : Matrix I I ℝ)
    (hNormal : (normal D W).det ≠ 0) (z : I → ℝ) :
    (Dᵀ * W) *ᵥ (z + D *ᵥ (-(loading D W *ᵥ z))) = 0 := by
  have hprod : (Dᵀ * W * D) * loading D W = Dᵀ * W := by
    change normal D W * ((normal D W)⁻¹ * (Dᵀ * W)) = Dᵀ * W
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hNormal),
      Matrix.one_mul]
  rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hprod, add_neg_cancel]

private theorem criterion_at_linear_fit (D : Matrix I K ℝ) (W : Matrix I I ℝ)
    (hNormal : (normal D W).det ≠ 0) (B : MomentSpace ≃L[ℝ] MomentSpace)
    (hW : Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) W = B.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap)
    (z : I → ℝ) :
    criterion W (z + D *ᵥ (-(loading D W *ᵥ z))) =
      ‖(residualSpace (B.toContinuousLinearMap.comp (derivativeMap D))).orthogonalProjectionOnto
        (B (WithLp.toLp 2 z))‖ ^ 2 := by
  let A := B.toContinuousLinearMap.comp (derivativeMap D)
  let r := z + D *ᵥ (-(loading D W *ᵥ z))
  have hnormal : A.adjoint (B (WithLp.toLp 2 r)) = 0 := by
    dsimp only [A]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    change (derivativeMap D).adjoint
      ((B.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap) (WithLp.toLp 2 r)) = 0
    rw [← hW, Matrix.toEuclideanCLM_toLp]
    change (derivativeMap D).adjoint.toLinearMap (WithLp.toLp 2 (W *ᵥ r)) = 0
    rw [adjoint_derivativeMap]
    change WithLp.toLp 2 (Dᵀ *ᵥ (W *ᵥ r)) = 0
    rw [Matrix.mulVec_mulVec, loading_normal_eq D W hNormal z]
    rfl
  have hfit : B (WithLp.toLp 2 r) = (residualSpace A).starProjection (B (WithLp.toLp 2 z)) := by
    have hr : B (WithLp.toLp 2 r) = B (WithLp.toLp 2 z) +
        A (WithLp.toLp 2 (-(loading D W *ᵥ z))) := by
      change B (WithLp.toLp 2 ((z + D *ᵥ (-(loading D W *ᵥ z))) : I → ℝ)) = _
      rw [WithLp.toLp_add, map_add]
      rfl
    rw [hr] at hnormal ⊢
    exact fitted_eq_projection A _ _ hnormal
  calc
    criterion W r = ⟪WithLp.toLp 2 r, Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) W (WithLp.toLp 2 r)⟫ := by
      rw [Matrix.inner_toEuclideanCLM]
      rfl
    _ = ‖B (WithLp.toLp 2 r)‖ ^ 2 := by
      rw [hW, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
      rfl
    _ = _ := by rw [hfit]; rfl

/-- The actual fitted GMM criterion, multiplied by the sample size, has a central
chi-square limit under the efficient weight. The joint limit is the one provided
by the sample-moment GMM expansion. -/
theorem tendstoInDistribution_minimizedCriterion
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : Matrix I K ℝ) (W : Matrix I I ℝ)
    (B : MomentSpace ≃L[ℝ] MomentSpace)
    (hD : Function.Injective D.mulVec) (hNormal : (normal D W).det ≠ 0)
    (hW : Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) W = B.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap)
    {g fitted : ℕ → Ω → I → ℝ} {δ : ℕ → Ω → K → ℝ} {S : Ω' → I → ℝ}
    {Jₙ : ℕ → Ω → Matrix I K ℝ} {Wₙ : ℕ → Ω → Matrix I I ℝ}
    (hjoint : TendstoInDistribution (fun n ω => (g n ω, δ n ω)) atTop
      (fun ω => (S ω, -(loading D W *ᵥ S ω))) (fun _ => μ) ν)
    (hfit : ∀ (n : ℕ) ω, Real.sqrt n • fitted n ω = g n ω + Jₙ n ω *ᵥ δ n ω)
    (hparams : TendstoInMeasure μ (fun n ω => (Jₙ n ω, Wₙ n ω)) atTop (fun _ => (D, W)))
    (hparamMeas : ∀ n, AEMeasurable (fun ω => (Jₙ n ω, Wₙ n ω)) μ)
    [IsGaussian (ν.map (fun ω => WithLp.toLp 2 (S ω) : Ω' → MomentSpace))]
    (hmean : (∫ x, x ∂ν.map (fun ω => WithLp.toLp 2 (S ω) : Ω' → MomentSpace)) = 0)
    (hcov : ∀ u v, covarianceBilin (ν.map (fun ω => WithLp.toLp 2 (S ω) : Ω' → MomentSpace))
      (B.toContinuousLinearMap.adjoint u) (B.toContinuousLinearMap.adjoint v) = ⟪u, v⟫) :
    ∃ J : Ω' → ℝ,
      TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * criterion (Wₙ n ω) (fitted n ω))
        atTop J (fun _ => μ) ν ∧
      HasLaw J (centralChiSquare (Fintype.card I - Fintype.card K)) ν := by
  let A := B.toContinuousLinearMap.comp (derivativeMap D)
  let Z : Ω' → MomentSpace := fun ω => WithLp.toLp 2 (S ω)
  have hZ : AEMeasurable Z ν :=
    (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.comp_aemeasurable hjoint.aemeasurable_limit.fst
  have hstd : HasLaw (fun ω => B (Z ω)) (stdGaussian MomentSpace) ν := by
    refine ⟨B.continuous.measurable.comp_aemeasurable hZ, ?_⟩
    change ν.map (B.toContinuousLinearMap ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      B.toContinuousLinearMap.continuous.measurable.aemeasurable hZ,
      map_whitened_eq_stdGaussian _ _ hmean hcov]
  have ha : Function.Injective A := by
    apply B.injective.comp
    intro x y hxy
    apply (WithLp.equiv 2 (K → ℝ)).injective
    apply hD
    exact congrArg WithLp.ofLp hxy
  let projectionNorm (z : MomentSpace) := ‖(residualSpace A).orthogonalProjectionOnto z‖ ^ 2
  let J := projectionNorm ∘ (fun ω => B (Z ω))
  have hp : Measurable projectionNorm := by unfold projectionNorm; fun_prop
  have hlaw : HasLaw J (centralChiSquare (Fintype.card I - Fintype.card K)) ν := by
    refine ⟨hp.comp_aemeasurable hstd.aemeasurable, ?_⟩
    rw [show J = projectionNorm ∘ (fun ω => B (Z ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hstd.aemeasurable, hstd.map_eq]
    unfold projectionNorm
    rw [map_normSq_projection_stdGaussian, finrank_residualSpace A ha]
    simp
  let toEntries (z : Matrix I K ℝ × Matrix I I ℝ) :
      (I → K → ℝ) × (I → I → ℝ) := (Matrix.of.symm z.1, Matrix.of.symm z.2)
  have hEntries : Continuous toEntries :=
    (continuous_fst : Continuous (fun z : Matrix I K ℝ × Matrix I I ℝ => z.1)).prodMk continuous_snd
  have hEntriesMeas : Measurable toEntries :=
    ((Matrix.ofMeasurableEquiv I K ℝ).symm.measurable.comp measurable_fst).prodMk
      ((Matrix.ofMeasurableEquiv I I ℝ).symm.measurable.comp measurable_snd)
  let eval (x : ((I → ℝ) × (K → ℝ)) × ((I → K → ℝ) × (I → I → ℝ))) :=
    criterion (Matrix.of x.2.2) (x.1.1 + Matrix.of x.2.1 *ᵥ x.1.2)
  have heval : Continuous eval := by unfold eval criterion; fun_prop
  have hstats := hjoint.continuous_comp_prodMk_of_tendstoInMeasure_const
    heval (tendstoInMeasure_continuousAt_const hparams hEntries.continuousAt)
    (fun n => hEntriesMeas.comp_aemeasurable (hparamMeas n))
  simp only [eval, toEntries, Equiv.apply_symm_apply] at hstats
  refine ⟨J, hstats.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
    (Filter.Eventually.of_forall fun ω => ?_), hlaw⟩
  · rw [← hfit n ω]
    simp only [criterion, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  · exact criterion_at_linear_fit D W hNormal B hW (S ω)

end Econometrics.Inference.Overidentification
