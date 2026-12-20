module

public import Econometrics.Causal.MeanSelection
import Mathlib.Tactic.FieldSimp

/-! # Inverse weighting under mean exchangeability

General overlap needs an absolute integrability check for a signed weighted outcome.
A uniform positive lower bound is one way to discharge it.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Econometrics.Causal.MeanAdjustment

variable {Ω B D : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]
  [DecidableEq D] [MeasurableSingletonClass D] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → B} {A : Ω → D} {a : D} {y v : Ω → ℝ} {e : B → ℝ}

/-- Observable selected outcome divided by its propensity. -/
def ipw (X : Ω → B) (A : Ω → D) (y : Ω → ℝ) (a : D) (e : B → ℝ) (ω : Ω) : ℝ :=
  (e (X ω))⁻¹ * (selected A a ω * y ω)

theorem ipw_measurable (hx : Measurable X) (ha : Measurable A) (hy : Measurable y)
    (a : D) (he : Measurable e) : Measurable (ipw X A y a e) :=
  (he.comp hx).inv.mul ((selected_measurable ha a).mul hy)

omit [IsFiniteMeasure μ] in
theorem ipw_integrable (hx : Measurable X) (ha : Measurable A) (hy : Integrable y μ)
    (a : D) (he : Measurable e) {c : ℝ} (hc : 0 < c) (hl : ∀ᵐ x ∂μ.map X, c ≤ e x) :
    Integrable (ipw X A y a e) μ := by
  refine (numerator_integrable ha a hy).bdd_mul (c := c⁻¹)
    (he.comp hx).inv.aestronglyMeasurable ?_
  filter_upwards [ae_of_ae_map hx.aemeasurable hl] with ω hw
  change ‖(e (X ω))⁻¹‖ ≤ c⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hc.le.trans hw))]
  simpa only [one_div] using one_div_le_one_div_of_le hc hw

/-- IPW also holds for propensities approaching zero if the score is integrable. -/
theorem ipw_conditional (hx : Measurable X) (ha : Measurable A) (hy : Integrable y μ)
    (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) (he : Version μ X (selected A a) e)
    (hp : ∀ᵐ x ∂μ.map X, 0 < e x) (hw : Integrable (ipw X A y a e) μ) :
    μ[ipw X A y a e | MeasurableSpace.comap X ‹MeasurableSpace B›] =ᵐ[μ]
      μ[v | MeasurableSpace.comap X ‹MeasurableSpace B›] := by
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (measurable_in_covariates X he.1.inv) (g := selected A a * y) hw (numerator_integrable ha a hy)
  filter_upwards [hpull, numerator_eq hx ha hi hc hm,
    he.condExp_eq hx (selected_integrable ha a), ae_of_ae_map hx.aemeasurable hp]
    with ω h₁ h₂ h₃ h₄
  refine h₁.trans ?_
  simp only [Pi.mul_apply, h₂, ← h₃, Function.comp_apply, Pi.inv_apply]
  rw [← mul_assoc, inv_mul_cancel₀ h₄.ne', one_mul]

/-- Thus the weighted and potential means agree within every measurable covariate
subgroup, with no positive-mass requirement for this unnormalized statement. -/
theorem ipw_subgroup (hx : Measurable X) (ha : Measurable A) (hy : Integrable y μ)
    (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) (he : Version μ X (selected A a) e)
    (hp : ∀ᵐ x ∂μ.map X, 0 < e x) (hw : Integrable (ipw X A y a e) μ)
    {s : Set B} (hs : MeasurableSet s) :
    (∫ ω in X ⁻¹' s, ipw X A y a e ω ∂μ) = ∫ ω in X ⁻¹' s, v ω ∂μ := by
  have hs' : MeasurableSet[MeasurableSpace.comap X ‹MeasurableSpace B›] (X ⁻¹' s) := ⟨s,hs,rfl⟩
  rw [← setIntegral_condExp hx.comap_le hw hs', ← setIntegral_condExp hx.comap_le hi hs']
  exact integral_congr_ae (ae_restrict_of_ae (ipw_conditional hx ha hy hi hc hm he hp hw))

theorem ipw_mean (hx : Measurable X) (ha : Measurable A) (hy : Integrable y μ)
    (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) (he : Version μ X (selected A a) e)
    (hp : ∀ᵐ x ∂μ.map X, 0 < e x) (hw : Integrable (ipw X A y a e) μ) :
    (∫ ω, ipw X A y a e ω ∂μ) = ∫ ω, v ω ∂μ := by
  simpa using ipw_subgroup hx ha hy hi hc hm he hp hw MeasurableSet.univ

theorem ipw_bounded (hx : Measurable X) (ha : Measurable A) (hy : Integrable y μ)
    (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) (he : Version μ X (selected A a) e)
    {c : ℝ} (hpos : 0 < c) (hl : ∀ᵐ x ∂μ.map X, c ≤ e x) :
    Integrable (ipw X A y a e) μ ∧ (∫ ω, ipw X A y a e ω ∂μ) = ∫ ω, v ω ∂μ := by
  have h := ipw_integrable hx ha hy a he.1 hpos hl
  exact ⟨h, ipw_mean hx ha hy hi hc hm he (hl.mono fun _ h' => hpos.trans_le h') h⟩

end Econometrics.Causal.MeanAdjustment
