module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Conditional means carried on the covariate law

Versions are characterized by measurable-set tests. The space of covariates
is arbitrary. Only the response to be averaged takes real values.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Econometrics.Causal.MeanAdjustment

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]

/-- A measurable version of E[f | X], expressed on the covariate space. -/
def Version (μ : Measure Ω) (X : Ω → B) (f : Ω → ℝ) (g : B → ℝ) : Prop :=
  Measurable g ∧ Integrable g (μ.map X) ∧
    ∀ s, MeasurableSet s → (∫ b in s, g b ∂μ.map X) = ∫ ω in X ⁻¹' s, f ω ∂μ

/-- Indicator of receipt in the arm of interest. -/
def selected {D : Type*} [DecidableEq D] (A : Ω → D) (a : D) (ω : Ω) : ℝ :=
  if A ω = a then 1 else 0

variable {μ : Measure Ω} {X : Ω → B} {f : Ω → ℝ} {g : B → ℝ}

theorem Version.integral (h : Version μ X f g) :
    (∫ b, g b ∂μ.map X) = ∫ ω, f ω ∂μ := by
  simpa using h.2.2 univ MeasurableSet.univ

theorem Version.unique {k : B → ℝ} (h : Version μ X f g) (hk : Version μ X f k) :
    g =ᵐ[μ.map X] k := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ h.2.1 hk.2.1
  intro s hs _
  rw [h.2.2 s hs, hk.2.2 s hs]

omit [MeasurableSpace Ω] in
theorem measurable_in_covariates (X : Ω → B) (hg : Measurable g) :
    StronglyMeasurable[MeasurableSpace.comap X ‹MeasurableSpace B›] (g ∘ X) :=
  (hg.comp (show Measurable[MeasurableSpace.comap X ‹MeasurableSpace B›] X from
    fun s hs => ⟨s, hs, rfl⟩)).stronglyMeasurable

variable [IsFiniteMeasure μ]

theorem Version.condExp_eq (h : Version μ X f g) (hX : Measurable X) (hf : Integrable f μ) :
    g ∘ X =ᵐ[μ] μ[f | MeasurableSpace.comap X ‹MeasurableSpace B›] := by
  have hi := (integrable_map_measure h.1.aestronglyMeasurable hX.aemeasurable).mp h.2.1
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hf
    (fun _ _ _ => hi.integrableOn) ?_ (measurable_in_covariates X h.1).aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  rw [← h.2.2 s hs, setIntegral_map hs h.1.aestronglyMeasurable hX.aemeasurable]
  rfl

theorem exists_version (hX : Measurable X) (hf : Integrable f μ) :
    ∃ g, Version μ X f g := by
  have hc : StronglyMeasurable[MeasurableSpace.comap X ‹MeasurableSpace B›]
      (μ[f | MeasurableSpace.comap X ‹MeasurableSpace B›]) := stronglyMeasurable_condExp
  obtain ⟨g,hg,he⟩ := hc.exists_eq_measurable_comp
  refine ⟨g, hg.measurable, ?_, ?_⟩
  · rw [integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable, ← he]
    exact integrable_condExp
  · intro s hs
    rw [setIntegral_map hs hg.aestronglyMeasurable hX.aemeasurable]
    have hw := setIntegral_condExp hX.comap_le hf
      (show MeasurableSet[MeasurableSpace.comap X ‹MeasurableSpace B›] (X ⁻¹' s) from ⟨s,hs,rfl⟩)
    rw [he] at hw
    exact hw

end Econometrics.Causal.MeanAdjustment
