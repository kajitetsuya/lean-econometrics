module

public import Econometrics.Causal.MeanWeighting
import Mathlib.Tactic.Positivity

/-! # Integrability of weighted outcomes with weak overlap

Truncating the multiplier gives an integrability test in terms of the conditional
absolute moment. It applies to signed responses without an inverse-weight bound.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Econometrics.Causal.MeanAdjustment

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- To establish integrability of a weighted variable it suffices to control
the weight times its conditional absolute moment. -/
theorem integrable_mul_of_conditional_abs {M : MeasurableSpace Ω} (hm : M ≤ mΩ)
    {w f : Ω → ℝ} (hw : StronglyMeasurable[M] w) (hf : Integrable f μ)
    (hi : Integrable (fun ω => ‖w ω‖ * μ[(fun t => ‖f t‖) | M] ω) μ) :
    Integrable (w * f) μ := by
  let W (n : ℕ) (ω : Ω) := min ‖w ω‖ (n : ℝ)
  let F (n : ℕ) (ω : Ω) := W n ω * ‖f ω‖
  have hw' (n : ℕ) : StronglyMeasurable[M] (W n) := (hw.norm.measurable.min measurable_const).stronglyMeasurable
  have hw₀ (n : ℕ) (ω : Ω) : 0 ≤ W n ω := le_min (norm_nonneg _) (Nat.cast_nonneg _)
  have hi' (n : ℕ) : Integrable (F n) μ := by
    apply hf.norm.bdd_mul (c := (n : ℝ)) ((hw' n).mono hm).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ n ω)]
      exact min_le_right _ _
  have hf₀ (n : ℕ) : 0 ≤ᵐ[μ] F n :=
    Eventually.of_forall fun ω => mul_nonneg (hw₀ n ω) (norm_nonneg _)
  have hb (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ ∫ ω, ‖w ω‖ * μ[(fun t => ‖f t‖) | M] ω ∂μ := by
    rw [← integral_condExp hm (f := F n)]
    apply integral_mono_ae integrable_condExp hi
    have hp := condExp_mul_of_stronglyMeasurable_left (hw' n) (g := fun t => ‖f t‖)
      (hi' n) hf.norm
    have hn : 0 ≤ᵐ[μ] μ[(fun t => ‖f t‖) | M] :=
      condExp_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hp, hn] with ω he hpos
    change μ[W n * (fun t => ‖f t‖) | M] ω ≤ _
    rw [he, Pi.mul_apply]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hpos
  let G (n : ℕ) (ω : Ω) := ENNReal.ofReal (F n ω)
  have hg : Monotone G := by
    intro n k h ω
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min le_rfl (Nat.cast_le.mpr h)) (norm_nonneg _))
  refine ⟨(hw.mono hm).aestronglyMeasurable.mul hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hle : (fun ω => ENNReal.ofReal ‖(w * f) ω‖) ≤ ⨆ n, G n := by
    intro ω
    obtain ⟨n, hn⟩ := exists_nat_gt ‖w ω‖
    rw [iSup_apply]
    apply le_iSup_of_le n
    simp only [G, F, W, min_eq_left hn.le, Pi.mul_apply, norm_mul, le_refl]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  simp_rw [iSup_apply]
  rw [lintegral_iSup' (f := G) (fun n => (hi' n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun ω _ _ h => hg h ω)]
  refine lt_of_le_of_lt (iSup_le fun n => ?_)
    (show ENNReal.ofReal (∫ ω, ‖w ω‖ * μ[(fun t => ‖f t‖) | M] ω ∂μ) < ∞ from ENNReal.ofReal_lt_top)
  exact (ofReal_integral_eq_lintegral_ofReal (hi' n) (hf₀ n)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hb n))

variable {B D : Type*} [MeasurableSpace B] [MeasurableSpace D]
  [DecidableEq D] [MeasurableSingletonClass D] {X : Ω → B} {A : Ω → D}
  {a : D} {y v : Ω → ℝ} {e : B → ℝ}

/-- Exchangeability of the absolute first moment gives integrability under
pointwise overlap. This is an extra condition for a signed response. -/
theorem ipw_integrable_of_absolute_mean (hx : Measurable X) (ha : Measurable A)
    (hy : Integrable y μ) (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A (fun ω => |v ω|))
    (he : Version μ X (selected A a) e) (hp : ∀ᵐ x ∂μ.map X, 0 < e x) :
    Integrable (ipw X A y a e) μ := by
  refine integrable_mul_of_conditional_abs hx.comap_le (measurable_in_covariates X he.1.inv)
    (numerator_integrable ha a hy) ?_
  have hca : ConsistentInArm μ A a (fun ω => |y ω|) (fun ω => |v ω|) :=
    Filter.Eventually.mono hc fun ω h ha' => congrArg abs (h ha')
  have hnum := numerator_eq hx ha hi.abs hca hm
  have hnorm : (fun t => ‖selected A a t * y t‖) = selected A a * (fun t => |y t|) := by
    funext t
    by_cases h : A t = a <;> simp [selected, h, Real.norm_eq_abs]
  rw [hnorm]
  apply (integrable_condExp (μ := μ) (m := MeasurableSpace.comap X ‹MeasurableSpace B›)
    (f := fun t => |v t|)).congr
  filter_upwards [hnum, he.condExp_eq hx (selected_integrable ha a),
    ae_of_ae_map hx.aemeasurable hp] with ω h₁ h₂ h₃
  simp only [h₁, Pi.mul_apply, ← h₂, Function.comp_apply, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h₃), ← mul_assoc, inv_mul_cancel₀ h₃.ne', one_mul]

/-- For a nonnegative potential response, no additional absolute moment
condition or uniform overlap bound is needed. -/
theorem ipw_nonnegative (hx : Measurable X) (ha : Measurable A)
    (hy : Integrable y μ) (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) (hv : 0 ≤ᵐ[μ] v)
    (he : Version μ X (selected A a) e) (hp : ∀ᵐ x ∂μ.map X, 0 < e x) :
    Integrable (ipw X A y a e) μ ∧ (∫ ω, ipw X A y a e ω ∂μ) = ∫ ω, v ω ∂μ := by
  have hab : (fun t => |v t|) =ᵐ[μ] v := hv.mono fun _ h => abs_of_nonneg h
  have hm' : MeanExchangeable μ X A (fun t => |v t|) := by
    unfold MeanExchangeable at *
    exact (condExp_congr_ae hab).trans (hm.trans (condExp_congr_ae hab).symm)
  have hw := ipw_integrable_of_absolute_mean hx ha hy hi hc hm' he hp
  exact ⟨hw, ipw_mean hx ha hy hi hc hm he hp hw⟩

end Econometrics.Causal.MeanAdjustment
