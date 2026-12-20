module

/-!
# Profile-indexed potential outcomes

Treatment receipt and joint-intervention outcomes may depend on entire allocation profiles.
-/

@[expose] public section

namespace Econometrics.Causal

universe uι uA uT uΩ uY uE

/-- Treatment receipt under an assignment profile and the outcome under a joint assignment and
treatment intervention. `Ω` indexes the underlying states. -/
structure PotentialOutcomes (UnitIndex : Type uι) (Assignment : Type uA) (Treatment : Type uT)
    (Ω : Type uΩ) (Outcome : Type uY) where
  treatmentUnderAssignment : (UnitIndex → Assignment) → Ω → UnitIndex → Treatment
  outcomeUnderAssignmentTreatment :
    (UnitIndex → Assignment) → (UnitIndex → Treatment) → Ω → UnitIndex → Outcome

namespace PotentialOutcomes

variable {UnitIndex : Type uι} {Assignment : Type uA} {Treatment : Type uT}
  {Ω : Type uΩ} {Outcome : Type uY}
variable (response : PotentialOutcomes UnitIndex Assignment Treatment Ω Outcome)

/-- The assignment outcome uses the treatment profile that the assignment induces. -/
def outcomeUnderAssignment (assignment : UnitIndex → Assignment) (ω : Ω) : UnitIndex → Outcome :=
  response.outcomeUnderAssignmentTreatment assignment
    (response.treatmentUnderAssignment assignment ω) ω

/-- At the realized assignment and state, observed treatment and outcome agree with their
corresponding response maps. -/
def ConsistentAt (assignment : UnitIndex → Assignment) (ω : Ω)
    (observedTreatment : UnitIndex → Treatment) (observedOutcome : UnitIndex → Outcome) : Prop :=
  observedTreatment = response.treatmentUnderAssignment assignment ω ∧
    observedOutcome = response.outcomeUnderAssignmentTreatment assignment observedTreatment ω

theorem ConsistentAt.outcome_eq_outcomeUnderAssignment {assignment : UnitIndex → Assignment}
    {ω : Ω} {observedTreatment : UnitIndex → Treatment} {observedOutcome : UnitIndex → Outcome}
    {response : PotentialOutcomes UnitIndex Assignment Treatment Ω Outcome}
    (h : response.ConsistentAt assignment ω observedTreatment observedOutcome) :
    observedOutcome = response.outcomeUnderAssignment assignment ω := by
  obtain ⟨hTreatment, hOutcome⟩ := h
  simpa only [hTreatment, outcomeUnderAssignment] using hOutcome

/-- For the fixed state, each assignment outcome factors through the unit's exposure. -/
def ExposureSufficient {Exposure : Type uE} (ω : Ω)
    (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure)
    (outcomeUnderExposure : Exposure → UnitIndex → Outcome) : Prop :=
  ∀ assignment i,
    response.outcomeUnderAssignment assignment ω i =
      outcomeUnderExposure (exposureMapping assignment i) i

end PotentialOutcomes

end Econometrics.Causal
