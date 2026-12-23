module

import EconometricsExamples.ContinuousAdjustmentLaw
import Econometrics.Causal.WeakOverlap
import Mathlib.Tactic.Linarith

/-! # A propensity that approaches zero

Select whenever U ≤ X in the independent uniform design. Conditional on X=x
the selection probability is x. The selected unit score has finite first moment
although the reciprocal propensity has no uniform bound.
-/

open MeasureTheory Set Econometrics.Causal Econometrics.Causal.MeanAdjustment
open Econometrics.Examples.ContinuousAdjustment
noncomputable section
namespace Econometrics.Examples.WeakOverlap

def receipt (ω : ℝ × ℝ) := decide (U ω ≤ X ω)

theorem receipt_meas : Measurable receipt := by
  have he : receipt = fun ω => if U ω ≤ X ω then true else false := by
    funext ω
    by_cases h : U ω ≤ X ω <;> simp [receipt, h]
  rw [he]
  exact Measurable.ite (measurableSet_le U_meas X_meas) measurable_const measurable_const

theorem identity_propensity : Version μ X (selected receipt true) id := by
  refine ⟨measurable_id, ?_, ?_⟩
  · rw [X_law]
    exact Integrable.of_mem_Icc _ _ measurable_id.aemeasurable support
  intro s _
  have he : X ⁻¹' s = s ×ˢ univ := by ext ω; simp [X]
  have hi : IntegrableOn (selected receipt true) (s ×ˢ univ) (uniform.prod uniform) :=
    (selected_integrable receipt_meas true).integrableOn
  rw [X_law, he, μ, setIntegral_prod _ hi]
  simp only [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae support] with x hx
  have hf : (fun u => selected receipt true (x,u)) = (Iic x).indicator (1 : ℝ → ℝ) := by
    ext u
    by_cases h : u ≤ x <;> simp [selected, receipt, U, X, Set.indicator, h]
  rw [hf, integral_indicator_one measurableSet_Iic, uniform_cdf hx]
  rfl

theorem weak : ∀ᵐ x ∂μ.map X, 0 < x := by
  rw [X_law, uniform, ← restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hx.1

theorem no_lower_bound {c : ℝ} (hc : 0 < c) : ¬ (∀ᵐ x ∂μ.map X, c ≤ x) := by
  rw [X_law]
  intro h
  let t := min c 1 / 2
  have ht : 0 < t := half_pos (lt_min hc zero_lt_one)
  have ht' : t ≤ 1 := by unfold t; linarith [min_le_right c (1 : ℝ)]
  have htc : t < c := by unfold t; linarith [min_le_left c (1 : ℝ)]
  have hz : uniform (Iic t) = 0 := by
    refine measure_mono_null (t := {x | ¬ c ≤ x}) ?_ (ae_iff.mp h)
    exact fun _ hx => not_le.mpr (lt_of_le_of_lt hx htc)
  have hmass := uniform_cdf (x := t) ⟨ht.le, ht'⟩
  rw [measureReal_def, hz, ENNReal.toReal_zero] at hmass
  exact ht.ne hmass

/-- A direct test of the weak-overlap theorem with a unit response. -/
theorem weighted :
    Integrable (ipw X receipt (fun _ => 1) true id) μ ∧
      (∫ ω, ipw X receipt (fun _ => 1) true id ω ∂μ) = 1 := by
  have hc : ConsistentInArm μ receipt true (fun _ => (1 : ℝ)) (fun _ => 1) :=
    Filter.Eventually.of_forall fun _ _ => rfl
  have hm : MeanExchangeable μ X receipt (fun _ => 1) :=
    of_covariates μ X_meas receipt_meas (g := fun _ => 1) measurable_const
  simpa using ipw_nonnegative X_meas receipt_meas (integrable_const _) (integrable_const _)
    hc hm (Filter.Eventually.of_forall fun _ => zero_le_one) identity_propensity weak

#print axioms weighted
#print axioms no_lower_bound
end Econometrics.Examples.WeakOverlap
