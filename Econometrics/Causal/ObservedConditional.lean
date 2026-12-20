module

public import Econometrics.Causal.MeanAdjustment

/-! # Observed-law versions of conditional means

All choices are made on the observed law. The underlying probability space may
change, including its unobserved coordinates.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Econometrics.Causal.MeanAdjustment

variable {Ω B D R : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]
  [MeasurableSpace R]

/-- A representative selected from the integral characterization. The fallback is
irrelevant for integrable statistics with measurable covariates under finite laws. -/
def conditional (P : Measure R) (x : R → B) (f : R → ℝ) : B → ℝ := by
  classical
  exact if h : ∃ g, Version P x f g then h.choose else 0

theorem conditional_version {P : Measure R} [IsFiniteMeasure P] {x : R → B} {f : R → ℝ}
    (hx : Measurable x) (hi : Integrable f P) :
    Version P x f (conditional P x f) := by
  have h := exists_version hx hi
  rw [conditional, dite_eq_left h]
  exact h.choose_spec

/-- The canonical version under the record distribution also works on the source space. -/
theorem conditional_pullback {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : Ω → R} {x : R → B} {f : R → ℝ} (hr : Measurable r) (hx : Measurable x)
    (hf : Measurable f) (hi : Integrable (f ∘ r) μ) :
    Version μ (x ∘ r) (f ∘ r) (conditional (μ.map r) x f) := by
  have hv := conditional_version hx
    ((integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).mpr hi)
  unfold Version
  rw [← Measure.map_map hx hr]
  refine ⟨hv.1, hv.2.1, ?_⟩
  intro s hs
  rw [hv.2.2 s hs, setIntegral_map (hx hs) hf.aestronglyMeasurable hr.aemeasurable]
  rfl

abbrev Record (B D : Type*) := (B × D) × ℝ

def observed (μ : Measure Ω) (X : Ω → B) (A : Ω → D) (y : Ω → ℝ) : Measure (Record B D) :=
  μ.map fun ω => ((X ω, A ω), y ω)

def covariate (r : Record B D) := r.1.1
def treatment (r : Record B D) := r.1.2

def covariateLaw (P : Measure (Record B D)) := P.map covariate

theorem covariateLaw_observed {μ : Measure Ω} {X : Ω → B} {A : Ω → D} {y : Ω → ℝ}
    (hx : Measurable X) (ha : Measurable A) (hy : Measurable y) :
    covariateLaw (observed μ X A y) = μ.map X := by
  have h : Measurable (covariate (B := B) (D := D)) := measurable_fst.comp measurable_fst
  rw [covariateLaw, observed, Measure.map_map h ((hx.prodMk ha).prodMk hy)]
  rfl

variable [DecidableEq D]

def propensity (P : Measure (Record B D)) (a : D) :=
  conditional P covariate (selected treatment a)

def numerator (P : Measure (Record B D)) (a : D) :=
  conditional P covariate (selected treatment a * Prod.snd)

def regression (P : Measure (Record B D)) (a : D) : B → ℝ :=
  numerator P a / propensity P a

def standardized (P : Measure (Record B D)) (a : D) :=
  ∫ x, regression P a x ∂covariateLaw P

end Econometrics.Causal.MeanAdjustment
