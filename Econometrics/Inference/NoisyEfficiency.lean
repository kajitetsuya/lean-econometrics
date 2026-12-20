module

public import Econometrics.Inference.NoisyLikelihood
public import Econometrics.Inference.RegularVariance
import Mathlib.Tactic

/-! # A variance bound and attainment along an observed likelihood path

Local derivation using the transfer and scalar results associated with
van der Vaart (1998), Theorems 6.6 and 25.20. The regularity condition is
expressed in baseline-centered coordinates. It is a restriction along this
one path. Only competing procedures require a joint-limit hypothesis.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics Econometrics.Estimation
open scoped Topology ENNReal ProbabilityTheory

namespace Econometrics.NoisyAdjustment.Tilt
noncomputable section

/-- Baseline-centered learned statistic. -/
def fitted {Ω : Type*} (obs : ℕ → Ω → Obs) (n : ℕ) (ω : Ω) :=
  Real.sqrt n * (estimate obs n ω - target m)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (obs : ℕ → Ω → Obs) (hobs : ∀ k, Measurable (obs k)) (hi : iIndepFun obs μ)
  (hl : ∀ k, HasLaw (obs k) (law hp hm) μ)

include hobs in
theorem measurable_fitted (n : ℕ) : Measurable (fitted obs n) := by
  have h (k : ℕ) : Measurable (fun ω => learned obs n ω k) := meas_learned obs hobs n k
  unfold fitted estimate locationMean
  fun_prop

include hobs hi hl in
theorem fitted_joint (t : ℝ) :
    TendstoInDistribution (fun n ω => (fitted obs n ω, L obs t n ω)) atTop
      (fun y : ℝ => (y / 2, Real.exp (t*y - t^2/2))) (fun _ => μ) (gaussianReal 0 1) := by
  have hy (n : ℕ) : Measurable (fun ω => (fitted obs n ω, L obs t n ω)) :=
    (measurable_fitted obs hobs n).prodMk (measurable_L obs hobs t n)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (joint obs hobs hi hl t) ?_
    (fun n => (hy n).aemeasurable)
  refine tendstoInMeasure_of_tendsto_ae (fun n => ((hy n).sub
    (((measurable_delta obs hobs n).div_const _).prodMk (measurable_L obs hobs t n))).aestronglyMeasurable) ?_
  filter_upwards [linearization hp hm obs hobs hi hl (fun _ => Or.inr rfl)
    (fun _ => Or.inl rfl)] with ω hω
  apply tendsto_const_nhds.congr'
  filter_upwards [hω] with n hn
  have he : fitted obs n ω = delta obs n ω / 2 := by
    unfold fitted delta S
    rw [hn, ← Finset.mul_sum]
    ring
  simp [he]

/-- An exponential tilt translates a standard Gaussian. -/
private theorem change_law (t : ℝ) :
    (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (Real.exp (t*z - t^2/2))) =
      gaussianReal t 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  apply congrArg (Measure.withDensity (volume : Measure ℝ))
  funext z
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

include hobs hi hl in
/-- The shift equals the derivative in shift_limit times t. The learner need
not recover the perturbed, generally off-grid, nuisance functions. -/
theorem fitted_shift (t : ℝ) :
    let _ : ∀ n, IsProbabilityMeasure (alternative μ obs t n) :=
      alternative_prob obs hobs hi hl t
    TendstoInDistribution (fitted obs) atTop (fun y : ℝ => y/2 + t*(1/2))
      (alternative μ obs t) (gaussianReal 0 1) := by
  let _ : ∀ n, IsProbabilityMeasure (alternative μ obs t n) :=
    alternative_prob obs hobs hi hl t
  have h := tendstoInDistribution_likelihoodTransfer
    (R := alternative μ obs t) (Q := gaussianReal t 1)
    (measurable_fitted obs hobs) (measurable_L obs hobs t)
    (show Measurable (fun y : ℝ => y / 2) by fun_prop)
    (show Measurable (fun y : ℝ => Real.exp (t*y - t^2/2)) by fun_prop)
    (fun _ => ae_of_all _ fun _ => (Real.exp_pos _).le)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (fun _ => le_rfl) (change_law t) (fitted_joint obs hobs hi hl t)
  refine ⟨h.forall_aemeasurable, by fun_prop, ?_⟩
  have he : (gaussianReal 0 1).map (fun y : ℝ => y/2 + t*(1/2)) =
      (gaussianReal t 1).map (fun y : ℝ => y/2) := by
    rw [show (fun y : ℝ => y/2 + t*(1/2)) =
      (fun y : ℝ => y/2) ∘ (fun y => y + t) by funext y; simp; ring,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const, zero_add]
  have he' : (⟨(gaussianReal 0 1).map (fun y : ℝ => y/2 + t*(1/2)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      (⟨(gaussianReal t 1).map (fun y : ℝ => y/2), inferInstance⟩ : ProbabilityMeasure ℝ) := Subtype.ext he
  rw [he']
  exact h.tendsto

include hobs hi hl in
/-- Regular competitors with a common joint limit for positive directions.
The conclusion compares variances of limits. -/
theorem lower {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
    {Y V : B → ℝ} (hy : Measurable Y) (hY : HasLaw Y (gaussianReal 0 1) ν)
    (hv : Measurable V) (hs : MemLp V 2 ν)
    (X : ℕ → Ω → ℝ) (hx : ∀ n, Measurable (X n))
    (hj : ∀ t : ℝ, 0 < t → TendstoInDistribution (fun n ω => (X n ω, L obs t n ω)) atTop
      (fun w => (V w, Real.exp (t*Y w - t^2/2))) (fun _ => μ) ν)
    (hr : ∀ t : ℝ, 0 < t →
      let _ : ∀ n, IsProbabilityMeasure (alternative μ obs t n) := alternative_prob obs hobs hi hl t
      TendstoInDistribution X atTop (fun w => V w + t*(1/2)) (alternative μ obs t) ν) :
    (1/2 : ℝ)^2 ≤ Var[V;ν] := by
  let _ : ∀ t n, IsProbabilityMeasure (alternative μ obs t n) := alternative_prob obs hobs hi hl
  exact variance_lower_of_regular_limit (P := fun _ => μ) X hx hv hs hy hY
    (alternative μ obs) (L obs) (fun t _ => measurable_L obs hobs t)
    (fun _ _ _ => ae_of_all _ fun _ => (Real.exp_pos _).le) (fun _ _ _ => le_rfl) hj hr

end
end Econometrics.NoisyAdjustment.Tilt
