module

public import Econometrics.Causal.Randomization.ExposureVariance
public import Econometrics.Causal.Randomization.HorvitzThompson
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Design variance of a signed exposure contrast
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Econometrics.Causal

variable {UnitIndex Assignment Exposure Treatment Ω : Type*}

/-- The two signed exposure terms for every unit in the population. The true arm enters
positively. -/
abbrev ExposureContrastIndex (units : {s : Finset UnitIndex // s.Nonempty}) :=
  Bool × ↥units.val

/-- An arm contribution with the sign and population normalization of the exposure contrast. -/
noncomputable def signedExposureMark (units : {s : Finset UnitIndex // s.Nonempty})
    (outcome : Bool → UnitIndex → ℝ) (i : ExposureContrastIndex units) : ℝ :=
  (if i.1 then 1 else -1) * ((units.val.card : ℝ)⁻¹ * outcome i.1 i.2)

variable [MeasurableSpace (UnitIndex → Assignment)]

/-- Selection of a signed arm term is the existing exposure event for that arm and unit. -/
noncomputable def exposureContrastDesign (units : {s : Finset UnitIndex // s.Nonempty})
    (law : Measure (UnitIndex → Assignment)) [IsProbabilityMeasure law]
    (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure) (arms : Bool → Exposure)
    (measurableExposure : ∀ i : ExposureContrastIndex units,
      MeasurableSet (exposureEvent exposureMapping (arms i.1) i.2))
    (positiveExposure : ∀ i : ExposureContrastIndex units,
      0 < law.real (exposureEvent exposureMapping (arms i.1) i.2)) :
    ExposureVariance.Design (ExposureContrastIndex units) (UnitIndex → Assignment) where
  law := law
  isProbability := inferInstance
  selected i := exposureEvent exposureMapping (arms i.1) i.2
  measurable_selected := measurableExposure
  marginal_pos := positiveExposure

/-- The difference of the existing arm-specific exposure-mean estimators. -/
noncomputable def horvitzThompsonExposureContrast (units : {s : Finset UnitIndex // s.Nonempty})
    (law : Measure (UnitIndex → Assignment))
    (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure) (arms : Bool → Exposure)
    (observedOutcome : (UnitIndex → Assignment) → UnitIndex → ℝ) (z : UnitIndex → Assignment) : ℝ :=
  horvitzThompsonExposureMean units law exposureMapping (arms true) observedOutcome z -
    horvitzThompsonExposureMean units law exposureMapping (arms false) observedOutcome z

section FixedResponse

variable (units : {s : Finset UnitIndex // s.Nonempty})
  (law : Measure (UnitIndex → Assignment)) [IsProbabilityMeasure law]
  (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure) (arms : Bool → Exposure)
  (measurableExposure : ∀ i : ExposureContrastIndex units,
      MeasurableSet (exposureEvent exposureMapping (arms i.1) i.2))
  (positiveExposure : ∀ i : ExposureContrastIndex units,
      0 < law.real (exposureEvent exposureMapping (arms i.1) i.2))
  (response : PotentialOutcomes UnitIndex Assignment Treatment Ω ℝ) (ω : Ω)
  (outcomeUnderExposure : Exposure → UnitIndex → ℝ)
  (sufficient : response.ExposureSufficient ω exposureMapping outcomeUnderExposure)

local notation "D" => exposureContrastDesign units law exposureMapping arms measurableExposure positiveExposure
local notation "observed" => (fun z => response.outcomeUnderAssignment z ω)
local notation "V" => signedExposureMark units (fun a => outcomeUnderExposure (arms a))
local notation "M" => (fun z => signedExposureMark units (fun _ => observed z))

include sufficient

private theorem signedExposureMark_agrees (i : ExposureContrastIndex units)
    (z : UnitIndex → Assignment) (selected : z ∈ (D).selected i) :
    signedExposureMark units (fun _ => observed z) i = V i := by
  change exposureMapping z i.2 = arms i.1 at selected
  simp only [signedExposureMark]
  rw [sufficient z i.2, selected]

/-- Under fixed-state exposure sufficiency, the existing HT arm difference equals the HT
sum of signed exposure marks. -/
theorem horvitzThompsonExposureContrast_eq_htSum :
    horvitzThompsonExposureContrast units law exposureMapping arms observed = (D).htSum V := by
  funext z
  let contribution (a : Bool) (i : UnitIndex) :=
    (exposureEvent exposureMapping (arms a) i).indicator
      (fun z => (law.real (exposureEvent exposureMapping (arms a) i))⁻¹ * observed z i) z
  have term (i : ExposureContrastIndex units) :
      (D).maskedMark M i z / (D).marginal i =
        (if i.1 then 1 else -1) * ((units.val.card : ℝ)⁻¹ * contribution i.1 i.2) := by
    by_cases selected : z ∈ (D).selected i
    · have ha : z ∈ exposureEvent exposureMapping (arms i.1) i.2 := selected
      simp only [ExposureVariance.Design.maskedMark, Set.indicator_of_mem selected, contribution,
        Set.indicator_of_mem ha, signedExposureMark]
      change _ / law.real (exposureEvent exposureMapping (arms i.1) i.2) = _
      rw [div_eq_mul_inv]
      ring
    · have ha : z ∉ exposureEvent exposureMapping (arms i.1) i.2 := selected
      simp only [ExposureVariance.Design.maskedMark, Set.indicator_of_notMem selected, contribution,
        Set.indicator_of_notMem ha, zero_div, mul_zero]
  rw [(D).htSum_eq_observed M V (signedExposureMark_agrees units law exposureMapping arms
    measurableExposure positiveExposure response ω outcomeUnderExposure sufficient) z]
  simp_rw [term]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.sum_coe_sort]
  change (units.val.card : ℝ)⁻¹ * (∑ i ∈ units.val, contribution true i) -
    (units.val.card : ℝ)⁻¹ * (∑ i ∈ units.val, contribution false i) = _
  ring

/-- The joint-inclusion covariance formula gives the design variance of the ordinary
Horvitz–Thompson exposure contrast at a fixed response state. -/
theorem variance_horvitzThompsonExposureContrast :
    Var[horvitzThompsonExposureContrast units law exposureMapping arms observed; law] =
      (D).designVariance V := by
  rw [horvitzThompsonExposureContrast_eq_htSum units law exposureMapping arms measurableExposure
    positiveExposure response ω outcomeUnderExposure sufficient]
  exact (D).variance_htSum V

/-- The variance estimator built from the observed signed marks is conservative in design
expectation when some pairwise exposure events have zero probability. -/
theorem variance_horvitzThompsonExposureContrast_le_integral_conservative :
    Var[horvitzThompsonExposureContrast units law exposureMapping arms observed; law] ≤
      ∫ z, (D).conservativeVarianceEstimate M z ∂law := by
  rw [horvitzThompsonExposureContrast_eq_htSum units law exposureMapping arms measurableExposure
    positiveExposure response ω outcomeUnderExposure sufficient]
  exact (D).variance_le_integral_conservativeVarianceEstimate M V
    (signedExposureMark_agrees units law exposureMapping arms measurableExposure positiveExposure
      response ω outcomeUnderExposure sufficient)

end FixedResponse

end Econometrics.Causal
