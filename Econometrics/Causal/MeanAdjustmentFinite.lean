module

public import Econometrics.Causal.MeanAdjustment
public import Econometrics.Causal.Adjustment
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Finite adjustment as the singleton case of conditional-mean adjustment

The covariate and outcome labels are finite measurable spaces with measurable
singletons. Their observed joint law is obtained directly from AdjustmentModel.
The score assigned to each outcome label need not be injective.
-/
@[expose] public section

open MeasureTheory Set Econometrics.Causal.AdjustmentModel
noncomputable section
namespace Econometrics.Causal.MeanAdjustment.Finite

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (m : AdjustmentModel X Y)

/-- A record is a covariate, factual arm, and observed outcome label. -/
abbrev Record (X Y : Type*) := X × Bool × Y

/-- The observed probability measure, with the model's selected potential outcome. -/
def observed : Measure (Record X Y) :=
  (PMF.ofFintype (fun z : Record X Y =>
    ENNReal.ofReal (m.observedLaw z.1 z.2.1 z.2.2)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · simp only [Fintype.sum_prod_type, m.observedLaw_sum, ENNReal.ofReal_one]
      · intro z _
        exact m.observedLaw_nonneg _ _ _)).toMeasure

instance : IsProbabilityMeasure (observed m) := by unfold observed; infer_instance

def assigned (z : Record X Y) := z.2.1
def outcome (value : Y → ℝ) (z : Record X Y) := value z.2.2

theorem integral_observed (f : Record X Y → ℝ) :
    (∫ z, f z ∂observed m) = ∑ x, ∑ d, ∑ y, m.observedLaw x d y * f (x,d,y) := by
  unfold observed
  rw [PMF.integral_eq_sum]
  simp only [Fintype.sum_prod_type, PMF.ofFintype_apply, smul_eq_mul,
    ENNReal.toReal_ofReal (m.observedLaw_nonneg _ _ _)]

theorem test_stratum (f : Record X Y → ℝ) (x : X) :
    (∫ z in Prod.fst ⁻¹' {x}, f z ∂observed m) =
      ∑ d, ∑ y, m.observedLaw x d y * f (x,d,y) := by
  classical
  rw [← integral_indicator (measurable_fst (measurableSet_singleton _)), integral_observed]
  rw [Finset.sum_eq_single x]
  · simp [Set.indicator]
  · intro x' _ hx'
    simp [Set.indicator, hx']
  · simp

/-- Any conditional expectation on the covariates is determined on positive strata. -/
theorem version_cell {f : Record X Y → ℝ} {g : X → ℝ}
    (h : Version (observed m) Prod.fst f g) (x : X) :
    covariateMass m.observedLaw x * g x =
      ∑ d, ∑ y, m.observedLaw x d y * f (x,d,y) := by
  have he := h.2.2 {x} (measurableSet_singleton _)
  rw [setIntegral_map (measurableSet_singleton _) h.1.aestronglyMeasurable
    measurable_fst.aemeasurable, test_stratum, test_stratum] at he
  simpa only [covariateMass, armMass, Finset.sum_mul] using he

/-- The observed arm indicator and the arm-weighted outcome have versions. -/
theorem versions_exist (value : Y → ℝ) (a : Bool) :
    ∃ e b, Version (observed m) Prod.fst (selected assigned a) e ∧
      Version (observed m) Prod.fst (selected assigned a * outcome value) b := by
  obtain ⟨e, he⟩ := exists_version (μ := observed m) (f := selected assigned a)
    measurable_fst Integrable.of_finite
  obtain ⟨b, hb⟩ := exists_version (μ := observed m) (f := selected assigned a * outcome value)
    measurable_fst Integrable.of_finite
  exact ⟨e,b,he,hb⟩

variable {e b : X → ℝ} {value : Y → ℝ} {a : Bool}

theorem propensity_eq (he : Version (observed m) Prod.fst (selected assigned a) e)
    {x : X} (hx : 0 < covariateMass m.observedLaw x) :
    e x = armMass m.observedLaw x a / covariateMass m.observedLaw x := by
  rw [eq_div_iff hx.ne', mul_comm]
  rw [version_cell m he]
  cases a <;> simp [selected, assigned, armMass]

theorem numerator_eq
    (hb : Version (observed m) Prod.fst (selected assigned a * outcome value) b)
    {x : X} (hx : 0 < covariateMass m.observedLaw x) :
    b x = armMoment value m.observedLaw x a / covariateMass m.observedLaw x := by
  rw [eq_div_iff hx.ne', mul_comm]
  rw [version_cell m hb]
  cases a <;> simp [selected, assigned, outcome, armMoment]

theorem positive (he : Version (observed m) Prod.fst (selected assigned a) e)
    (hov : m.PositiveOverlap) {x : X} (hx : 0 < covariateMass m.observedLaw x) : 0 < e x := by
  rw [propensity_eq m he hx]
  exact div_pos (hov _ _ hx) hx

theorem covariate_mass (x : X) :
    ((observed m).map Prod.fst).real {x} = covariateMass m.observedLaw x := by
  have h := test_stratum m (fun _ => 1) x
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton _)]
  simpa only [setIntegral_const, smul_eq_mul, mul_one, armMass, covariateMass] using h

/-- Finite positive overlap supplies almost-sure positivity under the covariate law. -/
theorem positive_ae (he : Version (observed m) Prod.fst (selected assigned a) e)
    (hov : m.PositiveOverlap) : ∀ᵐ x ∂(observed m).map Prod.fst, 0 < e x := by
  apply ae_iff_of_countable.mpr
  intro x hx
  apply positive m he hov
  rw [← covariate_mass m x]
  exact ENNReal.toReal_pos hx (measure_ne_top _ _)

theorem response_eq (he : Version (observed m) Prod.fst (selected assigned a) e)
    (hb : Version (observed m) Prod.fst (selected assigned a * outcome value) b)
    {x : X} (hx : 0 < covariateMass m.observedLaw x) :
    (b / e) x = armMoment value m.observedLaw x a / armMass m.observedLaw x a := by
  rw [Pi.div_apply, propensity_eq m he hx, numerator_eq m hb hx, div_div_div_cancel_right₀ hx.ne']

/-- Strata of zero mass contribute zero regardless of the chosen versions. -/
theorem standardization_eq (he : Version (observed m) Prod.fst (selected assigned a) e)
    (hb : Version (observed m) Prod.fst (selected assigned a * outcome value) b) :
    (∫ x, (b / e) x ∂(observed m).map Prod.fst) =
      standardizedMean value m.observedLaw a := by
  rw [integral_map measurable_fst.aemeasurable (hb.1.div he.1).aestronglyMeasurable,
    integral_observed, standardizedMean]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (c : ℝ) : (∑ d, ∑ y, m.observedLaw x d y * c) = covariateMass m.observedLaw x * c := by
    simp only [covariateMass, armMass, Finset.sum_mul]
  change (∑ d, ∑ y, m.observedLaw x d y * (b / e) x) = _
  rw [h]
  rcases (m.covariateMass_nonneg x).eq_or_lt with hz | hx
  · simp [← hz]
  · rw [response_eq m he hb hx]

/-- Under the finite model assumptions this distributional calculation equals the arm mean. -/
theorem integral_eq_armMean (he : Version (observed m) Prod.fst (selected assigned a) e)
    (hb : Version (observed m) Prod.fst (selected assigned a * outcome value) b)
    (hex : m.MeanExchangeable value) (hov : m.PositiveOverlap) :
    (∫ x, (b / e) x ∂(observed m).map Prod.fst) = m.armMean value a :=
  (standardization_eq m he hb).trans (m.armMean_eq_standardizedMean value a hex hov).symm

end Econometrics.Causal.MeanAdjustment.Finite
