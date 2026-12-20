module

import Econometrics.Causal.MeanAdjustmentFinite
import Econometrics.Causal.MeanIdentification

/-! # Checking the observed-law standardization interface on finite response tables -/

open MeasureTheory Econometrics.Causal Econometrics.Causal.MeanAdjustment
open Econometrics.Causal.AdjustmentModel
noncomputable section
namespace Econometrics.Examples.FiniteMeanBridge

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  (m : AdjustmentModel X Y) (value : Y → ℝ)

def P : Measure (Record X Bool) :=
  observed (MeanAdjustment.Finite.observed m) Prod.fst
    MeanAdjustment.Finite.assigned (MeanAdjustment.Finite.outcome value)

private theorem prop (a : Bool) :
    Version (MeanAdjustment.Finite.observed m) Prod.fst
      (selected MeanAdjustment.Finite.assigned a) (propensity (P m value) a) :=
  propensity_version measurable_fst (measurable_of_finite _)
    (measurable_of_finite _) a

private theorem num (a : Bool) :
    Version (MeanAdjustment.Finite.observed m) Prod.fst
      (selected MeanAdjustment.Finite.assigned a * MeanAdjustment.Finite.outcome value)
      (numerator (P m value) a) :=
  numerator_version measurable_fst (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite a

/-- The canonical versions give the finite conditional ratios on supported strata. -/
theorem ratios (x : X) (a : Bool) (hx : 0 < covariateMass m.observedLaw x)
    (hov : m.PositiveOverlap) :
    propensity (P m value) a x = armMass m.observedLaw x a / covariateMass m.observedLaw x ∧
    0 < propensity (P m value) a x ∧
    numerator (P m value) a x = armMoment value m.observedLaw x a / covariateMass m.observedLaw x ∧
    regression (P m value) a x = armMoment value m.observedLaw x a / armMass m.observedLaw x a :=
  ⟨MeanAdjustment.Finite.propensity_eq m (prop m value a) hx,
    MeanAdjustment.Finite.positive m (prop m value a) hov hx,
    MeanAdjustment.Finite.numerator_eq m (num m value a) hx,
    MeanAdjustment.Finite.response_eq m (prop m value a) (num m value a) hx⟩

/-- A numerical outcome map may identify several labels. The two standardized
expressions agree even if some strata have zero probability. -/
theorem arm_agreement (a : Bool) :
    standardized (P m value) a = standardizedMean value m.observedLaw a := by
  have ha : Measurable (MeanAdjustment.Finite.assigned (X := X) (Y := Y)) :=
    measurable_of_finite _
  have hy : Measurable (MeanAdjustment.Finite.outcome (X := X) value) := measurable_of_finite _
  rw [standardized, P, covariateLaw_observed measurable_fst ha hy]
  exact MeanAdjustment.Finite.standardization_eq m (prop m value a) (num m value a)

theorem ate_agreement (hex : m.MeanExchangeable value) (hov : m.PositiveOverlap) :
    standardized (P m value) true - standardized (P m value) false = m.ate value := by
  rw [arm_agreement, arm_agreement, m.ate_eq_standardized value hex hov]

#print axioms ratios
#print axioms arm_agreement
#print axioms ate_agreement

end Econometrics.Examples.FiniteMeanBridge
