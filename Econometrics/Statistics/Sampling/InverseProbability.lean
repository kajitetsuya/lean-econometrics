module

public import Mathlib.MeasureTheory.Integral.Average

/-!
# Inverse inclusion probabilities

Weighting the observed outcome by the inverse mass of its inclusion event gives its
conditional average over that event. A fixed outcome is recovered in expectation.
-/

public section

open MeasureTheory

namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

/-- The integral of the inverse-probability-weighted outcome on `s` is its average on `s`.
On an event of positive finite mass, this average is the conditional expectation of an
outcome integrable under the restricted measure. -/
theorem integral_invProbabilityIndicator_eq_setAverage (hs : MeasurableSet s) (Y : Ω → ℝ) :
    (∫ ω, s.indicator (fun x => (μ.real s)⁻¹ * Y x) ω ∂μ) = ⨍ ω in s, Y ω ∂μ := by
  rw [integral_indicator hs, integral_const_mul, setAverage_eq, smul_eq_mul]

/-- If the outcome is almost surely fixed on a positive-mass inclusion event, its
inverse-inclusion-probability-weighted integral is the fixed value. -/
theorem integral_invProbabilityIndicator_of_ae_eq [IsFiniteMeasure μ]
    (hs : MeasurableSet s) (h : μ s ≠ 0) {Y : Ω → ℝ} {a : ℝ}
    (hY : Y =ᵐ[μ.restrict s] (fun _ => a)) :
    (∫ ω, s.indicator (fun x => (μ.real s)⁻¹ * Y x) ω ∂μ) = a := by
  have hmass : μ.real s ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ s)).mpr h
  rw [integral_invProbabilityIndicator_eq_setAverage hs, setAverage_eq,
    integral_congr_ae hY, setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hmass, one_mul]

/-- A fixed value observed on a positive-mass event is recovered in expectation
by weighting it by the inverse inclusion probability. -/
theorem integral_invProbabilityIndicator [IsFiniteMeasure μ]
    (hs : MeasurableSet s) (h : μ s ≠ 0) (a : ℝ) :
    (∫ ω, s.indicator (fun _ => (μ.real s)⁻¹ * a) ω ∂μ) = a :=
  integral_invProbabilityIndicator_of_ae_eq hs h (Filter.EventuallyEq.rfl)

end Econometrics.Statistics
