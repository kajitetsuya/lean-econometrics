module

public import Econometrics.Estimation.TwoStepFit
public import Econometrics.Estimation.TwoStepSampleCLT
public import Econometrics.Estimation.GMMInterval


/-! # Structural-score limits for the two-instrument design

The weight may depend on the observations in the score. Identity weighting and
inverse empirical instrument Gram weighting have the same limit in this experiment.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Estimation.TwoStepSample
open GMM

variable (β : ℝ)

/-- A common limit for all regular, consistently estimated weights. -/
theorem fit_limit {Wₙ : ℕ → Sample → Weight} {W : Weight}
    (hw : TendstoInMeasure law Wₙ atTop (fun _ => W))
    (hm : ∀ n, Measurable (Wₙ n)) (hn : (normal A₀ W).det ≠ 0) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (linearEstimate (A n ω) (Wₙ n ω) (q β n ω) - fun _ => β))
      atTop (fun ω => loading A₀ W *ᵥ S ω) (fun _ => law) G :=
  linearEstimate_limit (q β) (fun _ => β) (fun n => Real.sqrt n)
    A_consistent hw A_measurable hm
    (fun n => measurable_linearEstimate (A_measurable n) (hm n) (q_measurable β n))
    hn (scoreCLT β)

theorem identity_limit :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n • (linearEstimate (A n ω) 1 (q β n ω) - fun _ => β))
      atTop (fun ω => loading A₀ 1 *ᵥ S ω) (fun _ => law) G := by
  have hi : TendstoInMeasure law (fun _ : ℕ => fun _ => (1 : Weight)) atTop
      (fun _ => 1) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    simp [hε.not_ge]
  exact fit_limit β hi (fun _ => measurable_const) normal_identity_ne

theorem ivFit_limit :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (ivFit β n ω - fun _ => β))
      atTop (fun ω => loading A₀ 1 *ᵥ S ω) (fun _ => law) G := by
  have hi : TendstoInMeasure law (fun n ω => (H n ω)⁻¹) atTop (fun _ => 1) := by
    simpa only [inv_one] using tendstoInMeasure_inv H_consistent (by simp)
  simp_rw [ivFit_eq]
  exact fit_limit β hi (fun n => measurable_inv_realMatrix.comp (H_measurable n)) normal_identity_ne

/-- The variance for any limiting weight, on the scale of the normalized error. -/
theorem fit_gaussian (W : Weight) :
    HasGaussianLaw (fun ω => loading A₀ W *ᵥ S ω) G ∧
      scoreCovariance G (fun ω => loading A₀ W *ᵥ S ω) =
        sandwich (loading A₀ W) V := by
  obtain ⟨hg, hc⟩ := gaussian_mulVec_hasCovariance (loading A₀ W) S S_gaussian
  rw [S_covariance] at hc
  exact ⟨hg, hc⟩

theorem fit_variance (W : Weight) :
    Var[fun ω => (loading A₀ W *ᵥ S ω) 0; G] = sandwich (loading A₀ W) V 0 0 := by
  have ht := fit_gaussian W
  rw [← covariance_self (ht.1.eval 0).aemeasurable]
  exact congrFun (congrFun ht.2 0) 0

theorem identity_limit_variance :
    Var[fun ω => (loading A₀ 1 *ᵥ S ω) 0; G] = 37/50 :=
  (fit_variance 1).trans identity_variance

theorem efficient_limit_variance :
    Var[fun ω => (loading A₀ V⁻¹ *ᵥ S ω) 0; G] = 8/13 :=
  (fit_variance V⁻¹).trans efficient_variance

end Econometrics.Estimation.TwoStepSample
