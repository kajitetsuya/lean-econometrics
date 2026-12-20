module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite-population exposure means

The design law is a probability measure on complete assignment profiles. The finite population
entering the mean is specified by a nonempty finset of unit indices.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Econometrics.Causal

variable {UnitIndex Assignment Exposure : Type*}

/-- The event that the assignment gives unit `i` the specified exposure. -/
def exposureEvent (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure)
    (exposure : Exposure) (i : UnitIndex) : Set (UnitIndex → Assignment) :=
  {assignment | exposureMapping assignment i = exposure}

/-- The average potential outcome of the specified units under a common exposure. -/
noncomputable def finitePopulationExposureMean (units : {s : Finset UnitIndex // s.Nonempty})
    (outcomeUnderExposure : Exposure → UnitIndex → ℝ) (exposure : Exposure) : ℝ :=
  (units.val.card : ℝ)⁻¹ * ∑ i ∈ units.val, outcomeUnderExposure exposure i

/-- The Horvitz–Thompson estimate of a finite-population exposure mean at an assignment.
The denominator for each unit is its marginal exposure probability under the design law. -/
noncomputable def horvitzThompsonExposureMean [MeasurableSpace (UnitIndex → Assignment)]
    (units : {s : Finset UnitIndex // s.Nonempty}) (designLaw : Measure (UnitIndex → Assignment))
    (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure) (exposure : Exposure)
    (observedOutcome : (UnitIndex → Assignment) → UnitIndex → ℝ)
    (assignment : UnitIndex → Assignment) : ℝ :=
  (units.val.card : ℝ)⁻¹ * ∑ i ∈ units.val,
    (exposureEvent exposureMapping exposure i).indicator
      (fun z => (designLaw.real (exposureEvent exposureMapping exposure i))⁻¹ *
        observedOutcome z i) assignment

end Econometrics.Causal
