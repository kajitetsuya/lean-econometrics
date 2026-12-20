module

public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Bayesian updating from a dominated experiment

Local derivation via Mathlib's `ae_eq_posterior_of_compProd_eq`.
The extended nonnegative likelihood permits zeros. The prior supplies a
version on impossible observations and on observations of infinite evidence.
Only the comparison to disintegration needs a standard Borel parameter space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal
noncomputable section

namespace Econometrics.Inference.BayesUpdate

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  (μ : Measure Θ) (L : Θ → X → ℝ≥0∞)

/-- Marginal density of the observation. -/
def evidence (x : X) := ∫⁻ θ, L θ x ∂μ

variable [IsProbabilityMeasure μ] (hL : Measurable (Function.uncurry L))

/-- The normalized likelihood as a measurable update. The prior is the
fallback for both zero and infinite evidence. -/
def update (μ : Measure Θ) [IsProbabilityMeasure μ] (L : Θ → X → ℝ≥0∞)
    (h : Measurable (Function.uncurry L)) : Kernel X Θ where
  toFun x := if evidence μ L x = 0 ∨ evidence μ L x = ∞ then μ
    else (evidence μ L x)⁻¹ • μ.withDensity (fun θ => L θ x)
  measurable' := by
    have he : Measurable (evidence μ L) := h.lintegral_prod_left
    refine Measurable.ite ?_ measurable_const ?_
    · exact (he (measurableSet_singleton 0)).union (he (measurableSet_singleton ∞))
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    exact he.inv.mul h.lintegral_prod_left

theorem update_apply (x : X) :
    update μ L hL x = if evidence μ L x = 0 ∨ evidence μ L x = ∞ then μ
      else (evidence μ L x)⁻¹ • μ.withDensity (fun θ => L θ x) := rfl

instance : IsMarkovKernel (update μ L hL) := by
  constructor
  intro x
  rw [update_apply]
  split
  · infer_instance
  · rename_i h
    constructor
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact ENNReal.inv_mul_cancel (not_or.mp h).1 (not_or.mp h).2

variable {κ : Kernel Θ X} {ν : Measure X} [SFinite ν]

include hL in
/-- Evidence is a density for the predictive law. -/
theorem predictive (hk : ∀ᵐ θ ∂μ, κ θ = ν.withDensity (L θ)) :
    κ ∘ₘ μ = ν.withDensity (evidence μ L) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs]
  calc
    _ = ∫⁻ θ, ∫⁻ x in s, L θ x ∂ν ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hk] with θ hθ
      rw [hθ, withDensity_apply _ hs]
    _ = _ := lintegral_lintegral_swap hL.aemeasurable

variable [IsMarkovKernel κ]

include hL in
private theorem evidence_finite (hk : ∀ᵐ θ ∂μ, κ θ = ν.withDensity (L θ)) :
    ∀ᵐ x ∂ν, evidence μ L x < ∞ := by
  apply ae_lt_top hL.lintegral_prod_left
  have h := measure_ne_top (κ ∘ₘ μ) univ
  rw [predictive μ L hL hk, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  exact h

include hL in
/-- The fallback branch has zero predictive probability. -/
theorem evidence_valid (hk : ∀ᵐ θ ∂μ, κ θ = ν.withDensity (L θ)) :
    ∀ᵐ x ∂(κ ∘ₘ μ), evidence μ L x ≠ 0 ∧ evidence μ L x ≠ ∞ := by
  have he : Measurable (evidence μ L) := hL.lintegral_prod_left
  rw [predictive μ L hL hk, ae_withDensity_iff he]
  filter_upwards [evidence_finite μ L hL hk] with x hx
  exact fun hn => ⟨hn,hx.ne⟩

/-- Bayes' formula agrees with Mathlib's posterior under the predictive law.
Via `ProbabilityTheory.ae_eq_posterior_of_compProd_eq`. -/
theorem update_ae_posterior [StandardBorelSpace Θ] [Nonempty Θ]
    (hk : ∀ᵐ θ ∂μ, κ θ = ν.withDensity (L θ)) :
    ⇑(update μ L hL) =ᵐ[κ ∘ₘ μ] ⇑(κ†μ) := by
  apply ae_eq_posterior_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  have he : Measurable (evidence μ L) := hL.lintegral_prod_left
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs, predictive μ L hL hk,
    setLIntegral_withDensity_eq_setLIntegral_mul _ he
      ((update μ L hL).measurable_coe ht) hs]
  calc
    _ = ∫⁻ x in s, ∫⁻ θ in t, L θ x ∂μ ∂ν := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [evidence_finite μ L hL hk] with x hx
      simp only [Pi.mul_apply,update_apply]
      by_cases h : evidence μ L x = 0
      · rw [h,zero_mul]
        exact (bot_unique (le_trans (setLIntegral_le_lintegral _ _) h.le)).symm
      · rw [ite_eq_right (not_or.mpr ⟨h,hx.ne⟩), Measure.smul_apply, smul_eq_mul,
          withDensity_apply _ ht, ← mul_assoc, ENNReal.mul_inv_cancel h hx.ne, one_mul]
    _ = ∫⁻ θ in t, ∫⁻ x in s, L θ x ∂ν ∂μ := (lintegral_lintegral_swap hL.aemeasurable).symm
    _ = _ := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hk] with θ hθ
      rw [hθ,withDensity_apply _ hs]

/-- A real log likelihood represents a positive likelihood section. At a
zero likelihood use the nonnegative update directly. This uses Mathlib's `Measure.tilted` convention. -/
theorem update_eq_tilted (x : X) (f : Θ → ℝ) (hf : Integrable (fun θ => Real.exp (f θ)) μ)
    (he : ∀ θ, L θ x = ENNReal.ofReal (Real.exp (f θ))) :
    update μ L hL x = μ.tilted f := by
  have hp := integral_exp_pos hf
  have hz : evidence μ L x = ENNReal.ofReal (∫ θ, Real.exp (f θ) ∂μ) := by
    unfold evidence
    simp_rw [he]
    exact (ofReal_integral_eq_lintegral_ofReal hf
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  rw [update_apply, hz, ite_eq_right (not_or.mpr
    ⟨(ENNReal.ofReal_pos.mpr hp).ne', ENNReal.ofReal_ne_top⟩),
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne'),
    Measure.tilted]
  congr 1
  funext θ
  rw [Pi.smul_apply, smul_eq_mul, he, ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv, mul_comm]

end Econometrics.Inference.BayesUpdate
end
