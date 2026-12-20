module

public import Econometrics.Causal.PotentialOutcomes
public import Econometrics.Causal.Randomization.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Econometrics.Statistics.Sampling.InverseProbability

/-!
# Design-unbiased estimation of exposure means
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Econometrics.Causal

variable {UnitIndex Assignment Treatment Ω Exposure : Type*}

/-- Under consistency, exact exposure sufficiency, and positive marginal exposure probabilities,
the Horvitz–Thompson estimator has expectation equal to the finite-population exposure mean.
Potential outcomes stay fixed at `ω` as assignments vary under `designLaw`. -/
theorem integral_horvitzThompsonExposureMean [MeasurableSpace (UnitIndex → Assignment)]
    (units : {s : Finset UnitIndex // s.Nonempty}) (designLaw : Measure (UnitIndex → Assignment))
    [IsProbabilityMeasure designLaw]
    (response : PotentialOutcomes UnitIndex Assignment Treatment Ω ℝ) (ω : Ω)
    (exposureMapping : (UnitIndex → Assignment) → UnitIndex → Exposure) (exposure : Exposure)
    (outcomeUnderExposure : Exposure → UnitIndex → ℝ)
    (observedTreatment : (UnitIndex → Assignment) → UnitIndex → Treatment)
    (observedOutcome : (UnitIndex → Assignment) → UnitIndex → ℝ)
    (consistency : ∀ᵐ z ∂designLaw, response.ConsistentAt z ω (observedTreatment z) (observedOutcome z))
    (exposureSufficiency : response.ExposureSufficient ω exposureMapping outcomeUnderExposure)
    (measurableExposure : ∀ i ∈ units.val, MeasurableSet (exposureEvent exposureMapping exposure i))
    (positiveExposure : ∀ i ∈ units.val, 0 < designLaw (exposureEvent exposureMapping exposure i)) :
    (∫ z, horvitzThompsonExposureMean units designLaw exposureMapping exposure observedOutcome z
      ∂designLaw) = finitePopulationExposureMean units outcomeUnderExposure exposure := by
  let weightedOutcome (i : UnitIndex) (z : UnitIndex → Assignment) : ℝ :=
    (exposureEvent exposureMapping exposure i).indicator
      (fun _ => (designLaw.real (exposureEvent exposureMapping exposure i))⁻¹ *
        outcomeUnderExposure exposure i) z
  have replaceObserved :
      ∀ᵐ z ∂designLaw,
        horvitzThompsonExposureMean units designLaw exposureMapping exposure observedOutcome z =
          (units.val.card : ℝ)⁻¹ * ∑ i ∈ units.val, weightedOutcome i z := by
    filter_upwards [consistency] with z hz
    unfold horvitzThompsonExposureMean
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases exposed : z ∈ exposureEvent exposureMapping exposure i
    · simp only [weightedOutcome, Set.indicator_of_mem exposed]
      have hOutcome := congrFun hz.outcome_eq_outcomeUnderAssignment i
      change exposureMapping z i = exposure at exposed
      rw [hOutcome, exposureSufficiency z i, exposed]
    · simp only [weightedOutcome, Set.indicator_of_notMem exposed]
  calc
    _ = ∫ z, (units.val.card : ℝ)⁻¹ * ∑ i ∈ units.val, weightedOutcome i z ∂designLaw :=
      integral_congr_ae replaceObserved
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum]
      · unfold finitePopulationExposureMean
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        exact Statistics.integral_invProbabilityIndicator (measurableExposure i hi)
          (ne_of_gt (positiveExposure i hi)) (outcomeUnderExposure exposure i)
      · intro i hi
        exact (integrable_const _).indicator (measurableExposure i hi)

end Econometrics.Causal
