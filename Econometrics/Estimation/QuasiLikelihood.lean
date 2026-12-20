module

public import Econometrics.Estimation.Extremum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian location quasi-likelihood

The working variance is one. The sample optimizer is the sample mean and the
population optimizer under the actual Gaussian law is its mean, for any variance.
The equivalent negative absolute-deviation criterion provides a uniform error
bound on the entire real parameter space.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology ProbabilityTheory

namespace Econometrics.Estimation

noncomputable section

/-- Unit-variance Gaussian log density. -/
def unitGaussianLogLikelihood (θ x : ℝ) : ℝ :=
  Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (x - θ) ^ 2 / 2

theorem unitGaussianLogLikelihood_eq_log_pdf (θ x : ℝ) :
    unitGaussianLogLikelihood θ x = Real.log (gaussianPDFReal θ 1 x) := by
  rw [unitGaussianLogLikelihood, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The location score is the observation minus the candidate parameter. -/
theorem hasDerivAt_unitGaussianLogLikelihood (θ x : ℝ) :
    HasDerivAt (fun b => unitGaussianLogLikelihood b x) (x - θ) θ := by
  have hDiff : HasDerivAt (fun b => x - b) (-1) θ := by
    exact (hasDerivAt_id θ).const_sub x
  unfold unitGaussianLogLikelihood
  convert ((hDiff.pow 2).div_const 2).const_sub (Real.log (Real.sqrt (2 * Real.pi))⁻¹) using 1
  ring

/-- Negative derivative of the score equals one at every sample value and location. -/
theorem hasDerivAt_unitGaussianScore (θ x : ℝ) :
    HasDerivAt (fun b => x - b) (-1) θ := by
  exact (hasDerivAt_id θ).const_sub x

/-- Expected working log likelihood under the actual Gaussian law. -/
def unitGaussianPopulationLogLikelihood (θ₀ : ℝ) (v : ℝ≥0) (θ : ℝ) : ℝ :=
  ∫ x, unitGaussianLogLikelihood θ x ∂gaussianReal θ₀ v

/-- The expected log-likelihood gap is quadratic around the true mean at every
actual variance. In particular the pseudo-true working location is still the mean. -/
theorem unitGaussianPopulationLogLikelihood_gap (θ₀ : ℝ) (v : ℝ≥0) (θ : ℝ) :
    unitGaussianPopulationLogLikelihood θ₀ v θ -
      unitGaussianPopulationLogLikelihood θ₀ v θ₀ = -(θ - θ₀) ^ 2 / 2 := by
  let ν := gaussianReal θ₀ v
  have hX : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_gaussianReal _
  have hInt (b : ℝ) : Integrable (fun x => unitGaussianLogLikelihood b x) ν := by
    have hCentered : MemLp (fun x : ℝ => x - b) 2 ν := hX.sub (memLp_const b)
    have hSquare := (memLp_two_iff_integrable_sq hCentered.aestronglyMeasurable).mp hCentered
    exact (integrable_const _).sub (hSquare.div_const 2)
  have hExpansion (x : ℝ) : unitGaussianLogLikelihood θ x - unitGaussianLogLikelihood θ₀ x =
      (θ - θ₀) * x + (θ₀ ^ 2 - θ ^ 2) / 2 := by
    unfold unitGaussianLogLikelihood
    ring
  change (∫ x, unitGaussianLogLikelihood θ x ∂ν) -
    (∫ x, unitGaussianLogLikelihood θ₀ x ∂ν) = _
  rw [← integral_sub (hInt θ) (hInt θ₀)]
  simp_rw [hExpansion]
  have hFirst : Integrable (fun x : ℝ => (θ - θ₀) * x) ν :=
    (hX.integrable (by norm_num)).const_mul _
  rw [integral_add hFirst (integrable_const _), integral_const_mul, integral_const]
  rw [show (∫ x, x ∂ν) = θ₀ from integral_id_gaussianReal]
  simp only [probReal_univ, one_smul]
  ring

/-- The actual mean uniquely maximizes the expected working log likelihood. -/
theorem unitGaussianPopulationLogLikelihood_maximizer_iff (θ₀ : ℝ) (v : ℝ≥0) (θ : ℝ) :
    (∀ b, unitGaussianPopulationLogLikelihood θ₀ v b ≤
      unitGaussianPopulationLogLikelihood θ₀ v θ) ↔ θ = θ₀ := by
  constructor
  · intro h
    have hOpt := h θ₀
    have hGap := unitGaussianPopulationLogLikelihood_gap θ₀ v θ
    have hSq : (θ - θ₀) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)
  · intro h b
    subst θ
    have hGap := unitGaussianPopulationLogLikelihood_gap θ₀ v b
    nlinarith [sq_nonneg (b - θ₀)]

variable {Ω : Type*}

/-- Empirical mean with the convention that the mean of the empty sample is zero. -/
def locationMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

/-- Average working log likelihood. -/
def unitGaussianSampleLogLikelihood (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (θ : ℝ) : ℝ :=
  locationMean (fun i ω => unitGaussianLogLikelihood θ (X i ω)) n ω

/-- The exact empirical score expansion about a candidate target. -/
theorem locationScore_expansion (X : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω)
    (θ θ₀ : ℝ) :
    locationMean (fun i ω => X i ω - θ) n ω =
      locationMean (fun i ω => X i ω - θ₀) n ω - (θ - θ₀) := by
  simp only [locationMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp
  ring

/-- The sample score vanishes at the sample mean. -/
theorem locationScore_eq_zero_at_fit (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    locationMean (fun i x => X i x - locationMean X n ω) n ω = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [locationMean]
  · simp only [locationMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
    ring

/-- Unit curvature makes the estimator error equal to the sample score at the target. -/
theorem locationMean_sub_eq_score (X : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω)
    (θ₀ : ℝ) :
    locationMean X n ω - θ₀ = locationMean (fun k ω => X k ω - θ₀) n ω := by
  have h := locationScore_expansion X n hn ω (locationMean X n ω) θ₀
  simp only [locationScore_eq_zero_at_fit] at h
  linarith

/-- Sample log likelihood is a constant minus half the squared distance to the optimizer. -/
theorem unitGaussianSampleLogLikelihood_gap (X : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0)
    (ω : Ω) (θ : ℝ) :
    unitGaussianSampleLogLikelihood X n ω θ -
      unitGaussianSampleLogLikelihood X n ω (locationMean X n ω) =
      -(θ - locationMean X n ω) ^ 2 / 2 := by
  let m := locationMean X n ω
  have hSum : ∑ i ∈ Finset.range n, X i ω = (n : ℝ) * m := by
    dsimp [m, locationMean]
    field_simp
  change locationMean (fun i ω => unitGaussianLogLikelihood θ (X i ω)) n ω -
    locationMean (fun i ω => unitGaussianLogLikelihood m (X i ω)) n ω = -(θ - m) ^ 2 / 2
  simp only [locationMean, ← sub_div, ← Finset.sum_sub_distrib]
  have hStep (i : ℕ) : unitGaussianLogLikelihood θ (X i ω) -
      unitGaussianLogLikelihood m (X i ω) = (θ - m) * X i ω + (m ^ 2 - θ ^ 2) / 2 := by
    unfold unitGaussianLogLikelihood
    ring
  simp_rw [hStep]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- The sample mean uniquely maximizes the average working log likelihood. -/
theorem unitGaussianSampleLogLikelihood_maximizer_iff
    (X : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω) (θ : ℝ) :
    (∀ b, unitGaussianSampleLogLikelihood X n ω b ≤ unitGaussianSampleLogLikelihood X n ω θ) ↔
      θ = locationMean X n ω := by
  constructor
  · intro h
    have hOpt := h (locationMean X n ω)
    have hGap := unitGaussianSampleLogLikelihood_gap X n hn ω θ
    have hSq : (θ - locationMean X n ω) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)
  · rintro rfl b
    have hGap := unitGaussianSampleLogLikelihood_gap X n hn ω b
    nlinarith [sq_nonneg (b - locationMean X n ω)]

/-- Optimizer-preserving criterion used to prove unrestricted consistency. -/
def locationCriterion (m θ : ℝ) : ℝ := -|θ - m|

theorem locationCriterion_maximizer_iff (m θ : ℝ) :
    (∀ b, locationCriterion m b ≤ locationCriterion m θ) ↔ θ = m := by
  constructor
  · intro h
    have hGap := h m
    simp only [locationCriterion, sub_self, abs_zero, neg_zero] at hGap
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
  · rintro rfl b
    simp [locationCriterion]

/-- Reverse triangle inequality bounds the transformed criterion uniformly. -/
theorem locationCriterion_uniform_error (m θ₀ θ : ℝ) :
    |locationCriterion m θ - locationCriterion θ₀ θ| ≤ |m - θ₀| := by
  unfold locationCriterion
  rw [show -|θ - m| - -|θ - θ₀| = -(|θ - m| - |θ - θ₀|) by ring, abs_neg]
  calc
    _ ≤ |(θ - m) - (θ - θ₀)| := abs_abs_sub_abs_le _ _
    _ = |m - θ₀| := by
      rw [show (θ - m) - (θ - θ₀) = -(m - θ₀) by ring, abs_neg]

/-- Apply extremum consistency to the optimizer-preserving criterion once the sample
mean converges in probability. The uniform-error bound is the sample mean error. -/
theorem tendstoInMeasure_location_quasiMLE
    [MeasurableSpace Ω] {μ : Measure Ω} {m fit R : ℕ → Ω → ℝ} (θ₀ : ℝ)
    (hOpt : ∀ n, ∀ᵐ ω ∂μ, locationCriterion (m n ω) θ₀ ≤
      locationCriterion (m n ω) (fit n ω) + R n ω)
    (hLimit : TendstoInMeasure μ m atTop (fun _ => θ₀))
    (hOptLimit : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ fit atTop (fun _ => θ₀) := by
  have hError : TendstoInMeasure μ (fun n ω => |m n ω - θ₀|) atTop (fun _ => 0) :=
    tendstoInMeasure_iff_dist.mpr fun ε hε => by
      simpa only [Real.dist_eq, sub_zero, abs_abs] using
        (tendstoInMeasure_iff_dist.mp hLimit ε hε)
  refine tendstoInMeasure_of_approximate_maximizer (Q := locationCriterion θ₀)
    (Qn := fun n ω => locationCriterion (m n ω))
    (U := fun n ω => |m n ω - θ₀|) ?_
    (fun n => ae_of_all _ fun ω => locationCriterion_uniform_error (m n ω) θ₀)
    hOpt hError hOptLimit
  · intro ε hε
    refine ⟨ε, hε, fun θ hθ => ?_⟩
    simpa [locationCriterion, Real.dist_eq] using hθ

end

end Econometrics.Estimation
