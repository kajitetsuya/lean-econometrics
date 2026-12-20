module

public import Econometrics.Estimation.GMMEfficiency
public import Econometrics.Statistics.Testing.NormalInterval
import Mathlib.Tactic.Abel

/-!
# Score inference under misspecification

White (1982), Econometrica 50, Theorems 2.2 and 3.2, pp. 4 and 6.
These are local transfer results. The target θ and the sampling inputs must
be justified separately. No correct specification assumption links the working
score to μ. A is the negative derivative of the population score, reversing
White's sign convention. Neither symmetry nor information equality is required.
The plug-in statement uses convergence in probability.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Econometrics.Estimation

open GMM

variable {I Ω Ω' : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {fit : ℕ → Ω → I → ℝ} {θ : I → ℝ} {rate : ℕ → ℝ} {S : Ω' → I → ℝ}

omit [DecidableEq I] in
private theorem sandwich_continuous :
    Continuous (fun p : Matrix I I ℝ × Matrix I I ℝ => sandwich p.1 p.2) := by
  unfold sandwich
  fun_prop

private theorem estimated_inverse (A : Matrix I I ℝ) (Aₙ : ℕ → Ω → Matrix I I ℝ)
    (hA : A.det ≠ 0) (ha : TendstoInMeasure μ Aₙ atTop (fun _ => A)) :
    TendstoInMeasure μ (fun n ω => (Aₙ n ω)⁻¹) atTop (fun _ => A⁻¹) :=
  tendstoInMeasure_continuousAt_const (f := fun M : Matrix I I ℝ => M⁻¹) ha
    (continuousAt_inv_realMatrix A hA)

omit [DecidableEq I] in
private theorem estimated_sandwich (A B : Matrix I I ℝ) (a b : ℕ → Ω → Matrix I I ℝ)
    (h : TendstoInMeasure μ (fun n ω => (a n ω, b n ω)) atTop (fun _ => (A,B))) :
    TendstoInMeasure μ (fun n ω => sandwich (a n ω) (b n ω)) atTop
      (fun _ => sandwich A B) := by
  let f := fun p : Matrix I I ℝ × Matrix I I ℝ => sandwich p.1 p.2
  have hf : ContinuousAt f (A,B) := sandwich_continuous.continuousAt
  change TendstoInMeasure μ (fun n ω => f (a n ω, b n ω)) atTop (fun _ => f (A,B))
  exact tendstoInMeasure_continuousAt_const (f := f) h hf

/-- Plug-in sandwich consistency at nonsingular population curvature. Singular
sample matrices use the total inverse. Local derivation from White (1982), Theorem 3.2, p. 6. -/
theorem misspecified_sandwich_consistent (A B : Matrix I I ℝ)
    (Aₙ Bₙ : ℕ → Ω → Matrix I I ℝ) (hA : A.det ≠ 0)
    (ha : TendstoInMeasure μ Aₙ atTop (fun _ => A))
    (hb : TendstoInMeasure μ Bₙ atTop (fun _ => B)) :
    TendstoInMeasure μ (fun n ω => sandwich (Aₙ n ω)⁻¹ (Bₙ n ω)) atTop
      (fun _ => sandwich A⁻¹ B) := by
  have hi := estimated_inverse A Aₙ hA ha
  exact estimated_sandwich A⁻¹ B (fun n ω => (Aₙ n ω)⁻¹) Bₙ
    (tendstoInMeasure_prod_const hi hb)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A score limit and two negligible errors give the fitted limit. The score
need only admit the stated local linear approximation at the fit. Gaussianity
is needed later for interval calibration. Local derivation from White (1982), Theorem 3.2, p. 6. -/
theorem misspecified_limit (A : Matrix I I ℝ)
    (score : ℕ → Ω → (I → ℝ) → I → ℝ) (hA : A.det ≠ 0)
    (hs : TendstoInDistribution (fun n ω => rate n • score n ω θ) atTop S (fun _ => μ) ν)
    (hf : TendstoInMeasure μ (fun n ω => rate n • score n ω (fit n ω)) atTop (fun _ => 0))
    (hl : TendstoInMeasure μ (fun n ω =>
      rate n • (score n ω (fit n ω) - score n ω θ + A *ᵥ (fit n ω - θ))) atTop (fun _ => 0))
    (hm : ∀ n, AEMeasurable (fit n) μ) :
    TendstoInDistribution (fun n ω => rate n • (fit n ω - θ)) atTop
      (fun ω => A⁻¹ *ᵥ S ω) (fun _ => μ) ν := by
  have hc : Continuous (fun x => A⁻¹ *ᵥ x) := continuous_const.matrix_mulVec continuous_id
  have hd : Continuous (fun p : (I → ℝ) × (I → ℝ) => A⁻¹ *ᵥ (p.1 - p.2)) :=
    hc.comp (continuous_fst.sub continuous_snd)
  have hp := tendstoInMeasure_prod_const hl hf
  have hr := tendstoInMeasure_continuousAt_const
    (f := fun p : (I → ℝ) × (I → ℝ) => A⁻¹ *ᵥ (p.1 - p.2)) hp hd.continuousAt
  have he (n : ℕ) (ω : Ω) :
      A⁻¹ *ᵥ (rate n • (score n ω (fit n ω) - score n ω θ + A *ᵥ (fit n ω - θ)) -
        rate n • score n ω (fit n ω)) =
        rate n • (fit n ω - θ) - A⁻¹ *ᵥ (rate n • score n ω θ) := by
    rw [← smul_sub, show score n ω (fit n ω) - score n ω θ + A *ᵥ (fit n ω - θ) -
      score n ω (fit n ω) = A *ᵥ (fit n ω - θ) - score n ω θ by abel,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec, smul_sub,
      Matrix.mulVec_smul]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hs.continuous_comp hc) ?_ ?_
  · simpa only [Function.comp_apply, he, sub_self, Matrix.mulVec_zero, Pi.sub_apply, Pi.zero_apply] using! hr
  · intro n
    exact (show Continuous (fun x => rate n • (x - θ)) by fun_prop).measurable.comp_aemeasurable
      (hm n)

/-- Calibrate a feasible Wald contrast from the transformed score limit.
The covariance is A⁻¹ B A⁻ᵀ with B the score limit covariance. Only the
chosen contrast must have positive variance. Local derivation from White (1982), Theorem 3.2, p. 6. -/
theorem misspecified_coverage (A : Matrix I I ℝ) (Aₙ Bₙ : ℕ → Ω → Matrix I I ℝ)
    (c : I → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hA : A.det ≠ 0)
    (hLimit : TendstoInDistribution (fun n ω => rate n • (fit n ω - θ)) atTop
      (fun ω => A⁻¹ *ᵥ S ω) (fun _ => μ) ν)
    (hG : HasGaussianLaw S ν) (hCenter : (∫ ω, c ⬝ᵥ (A⁻¹ *ᵥ S ω) ∂ν) = 0)
    (hPos : 0 < contrastVariance c (sandwich A⁻¹ (scoreCovariance ν S)))
    (ha : TendstoInMeasure μ Aₙ atTop (fun _ => A))
    (hb : TendstoInMeasure μ Bₙ atTop (fun _ => scoreCovariance ν S))
    (hmeas : ∀ n, AEMeasurable (fun ω => sandwich (Aₙ n ω)⁻¹ (Bₙ n ω)) μ) :
    Tendsto (fun n => μ.real {ω | c ⬝ᵥ θ ∈ contrastConfidenceSet (fit n ω) c
      (sandwich (Aₙ n ω)⁻¹ (Bₙ n ω)) (rate n) (normalCutoff α)}) atTop (𝓝 (1-α)) := by
  obtain ⟨hg,hcov⟩ := gaussian_mulVec_hasCovariance A⁻¹ S hG
  change scoreCovariance ν _ = sandwich A⁻¹ (scoreCovariance ν S) at hcov
  have ht := misspecified_sandwich_consistent A _ Aₙ Bₙ hA ha hb
  rw [← hcov] at hPos ht
  rw [← gaussianReal_normalCutoff hα₀ hα₁]
  exact feasible_contrast_coverage fit θ c rate _ _ hLimit hg hCenter hPos ht hmeas
    (normalCutoff α) (normalCutoff_pos hα₀ hα₁).le

end Econometrics.Estimation






