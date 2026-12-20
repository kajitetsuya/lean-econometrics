module

public import Econometrics.Estimation.LinearIV
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inference for regular 2SLS contrasts

Transfer a Gaussian instrument-score limit through the regular 2SLS loading and
a linear contrast, then use a consistent standard error to calibrate acceptance.
-/

open Econometrics.Statistics
open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise ProbabilityTheory Topology

public section

namespace Econometrics.Estimation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Ω' I K : Type*} [MeasurableSpace Ω'] [Fintype I] [Fintype K]
  [DecidableEq I] [DecidableEq K] {ν : Measure Ω'} [IsProbabilityMeasure ν]

omit [DecidableEq I] [DecidableEq K] [IsProbabilityMeasure ν] in
private theorem gaussianContrast_hasLaw (C : (K → ℝ) →ₗ[ℝ] ℝ) (L : Matrix K I ℝ)
    (S : Ω' → I → ℝ) (σ : ℝ) (hGaussian : HasGaussianLaw S ν)
    (hCenter : (∫ ω, C (L *ᵥ S ω) / σ ∂ν) = 0)
    (hVariance : Var[fun ω => C (L *ᵥ S ω) / σ; ν] = 1) :
    HasLaw (fun ω => C (L *ᵥ S ω) / σ) (gaussianReal 0 1) ν := by
  let loading : (I → ℝ) →L[ℝ] (K → ℝ) :=
    { toLinearMap := L.mulVecLin
      cont := continuous_const.matrix_mulVec continuous_id }
  let contrast : (K → ℝ) →L[ℝ] ℝ :=
    { toLinearMap := C
      cont := C.continuous_of_finiteDimensional }
  have hStd : HasGaussianLaw (fun ω => C (L *ᵥ S ω) / σ) ν := by
    have hm := hGaussian.map_fun (σ⁻¹ • (contrast.comp loading))
    change HasGaussianLaw (fun ω => σ⁻¹ * C (L *ᵥ S ω)) ν at hm
    simpa only [div_eq_mul_inv, mul_comm] using hm
  refine ⟨hStd.aemeasurable, ?_⟩
  rw [hStd.map_eq_gaussianReal, hCenter, hVariance]
  simp

/-- A regular 2SLS contrast has asymptotically normal studentized acceptance probabilities.
The distributional premise is a CLT for the centered instrument score. -/
theorem regularIV_contrast_coverage
    {Aₙ : ℕ → Ω → Matrix I K ℝ} {Gₙ : ℕ → Ω → Matrix I I ℝ} {qₙ : ℕ → Ω → I → ℝ}
    {A : Matrix I K ℝ} {G : Matrix I I ℝ} {q : I → ℝ} {β : K → ℝ}
    {S : Ω' → I → ℝ} (C : (K → ℝ) →ₗ[ℝ] ℝ) (se : ℕ → Ω → ℝ) (scale : ℕ → ℝ)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c)
    (hMoments : TendstoInMeasure μ (fun n ω => (Aₙ n ω, Gₙ n ω)) atTop (fun _ => (A, G)))
    (hMomentsMeas : ∀ n, AEMeasurable (fun ω => (Aₙ n ω, Gₙ n ω)) μ)
    (hqMeas : ∀ n, AEMeasurable (qₙ n) μ)
    (hG : G.det ≠ 0) (hN : (ivNormal A G).det ≠ 0) (hValid : q = A *ᵥ β)
    (hScore : TendstoInDistribution
      (fun n ω => scale n • ((qₙ n ω - Aₙ n ω *ᵥ β) - (q - A *ᵥ β))) atTop S (fun _ => μ) ν)
    (hGaussian : HasGaussianLaw S ν)
    (hCenter : (∫ ω, C (ivLoading A G *ᵥ S ω) / σ ∂ν) = 0)
    (hVariance : Var[fun ω => C (ivLoading A G *ᵥ S ω) / σ; ν] = 1)
    (hse : TendstoInMeasure μ (fun n ω => (se n ω)⁻¹) atTop (fun _ => σ⁻¹))
    (hseMeas : ∀ n, AEMeasurable (fun ω => (se n ω)⁻¹) μ) :
    Tendsto (fun n => μ.real {ω | scale n *
      (C (twoStageLeastSquares (Aₙ n ω) (Gₙ n ω) (qₙ n ω)) - C β) / se n ω ∈ Set.Icc (-c) c})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let Z (ω : Ω') : ℝ := C (ivLoading A G *ᵥ S ω) / σ
  have hZ : HasLaw Z (gaussianReal 0 1) ν :=
    gaussianContrast_hasLaw C (ivLoading A G) S σ hGaussian hCenter hVariance
  have hVec := tendstoInDistribution_twoStageLeastSquares scale hMoments hMomentsMeas
    hqMeas hG hN hValid hScore
  have hContrast := tendstoInDistribution_linearContrast C hVec
  have hRescale (ω : Ω') : σ * Z ω = C (ivLoading A G *ᵥ S ω) :=
    mul_div_cancel₀ _ hσ.ne'
  have hCLT : TendstoInDistribution
      (fun n ω => scale n * (C (twoStageLeastSquares (Aₙ n ω) (Gₙ n ω) (qₙ n ω)) - C β))
      atTop (fun ω => σ * Z ω) (fun _ => μ) ν := by
    simpa only [hRescale, map_smul, map_sub, smul_eq_mul,
      twoStageLeastSquares_eq_of_valid A G q β hN hValid] using hContrast
  exact studentized_contrast_coverage
    (fun n ω => C (twoStageLeastSquares (Aₙ n ω) (Gₙ n ω) (qₙ n ω))) se scale (C β)
    hσ.ne' hCLT hse hseMeas hZ c hc

end Econometrics.Estimation
