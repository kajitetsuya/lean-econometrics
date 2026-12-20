module

public import Econometrics.Causal.Randomization.HorvitzThompson
public import Econometrics.Causal.Randomization.CompleteDesign
import Mathlib.Tactic.FieldSimp

/-!
# Difference in means under complete randomization
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Econometrics.Causal

variable {UnitIndex Treatment Ω : Type*} [Fintype UnitIndex]

/-- The observed mean in an assignment arm, using the realized arm size. -/
noncomputable def sampleAssignmentMean (arm : Bool)
    (observedOutcome : (UnitIndex → Bool) → UnitIndex → ℝ) (z : UnitIndex → Bool) : ℝ :=
  let units := Finset.univ.filter (fun i => z i = arm)
  (units.card : ℝ)⁻¹ * ∑ i ∈ units, observedOutcome z i

/-- The mean observed in the treated arm minus the mean in the control arm. -/
noncomputable def differenceInMeans
    (observedOutcome : (UnitIndex → Bool) → UnitIndex → ℝ) (z : UnitIndex → Bool) : ℝ :=
  sampleAssignmentMean true observedOutcome z - sampleAssignmentMean false observedOutcome z

/-- The finite-population average of each unit's potential-outcome contrast by assignment. -/
noncomputable def finitePopulationAverageAssignmentEffect
    (outcomeUnderAssignment : Bool → UnitIndex → ℝ) : ℝ :=
  (Fintype.card UnitIndex : ℝ)⁻¹ *
    ∑ i, (outcomeUnderAssignment true i - outcomeUnderAssignment false i)

private theorem horvitzThompson_eq_sampleAssignmentMean
    [MeasurableSpace (UnitIndex → Bool)] (nonempty : (Finset.univ : Finset UnitIndex).Nonempty)
    (designLaw : Measure (UnitIndex → Bool)) (arm : Bool)
    (observedOutcome : (UnitIndex → Bool) → UnitIndex → ℝ) (z : UnitIndex → Bool)
    (count : ℕ) (count_pos : 0 < count)
    (fixedCount : (Finset.univ.filter (fun i => z i = arm)).card = count)
    (marginal : ∀ i, designLaw.real (exposureEvent (fun z j => z j) arm i) =
      (count : ℝ) / (Fintype.card UnitIndex : ℝ)) :
    horvitzThompsonExposureMean ⟨Finset.univ, nonempty⟩ designLaw
        (fun z i => z i) arm observedOutcome z = sampleAssignmentMean arm observedOutcome z := by
  unfold horvitzThompsonExposureMean sampleAssignmentMean
  simp only [Finset.card_univ, Set.indicator_apply, exposureEvent, Set.mem_ofPred_eq,
    fixedCount, ← Finset.sum_filter]
  have marginal' (i : UnitIndex) : designLaw.real {z | z i = arm} =
      (count : ℝ) / (Fintype.card UnitIndex : ℝ) := marginal i
  simp only [marginal']
  have cardinality_ne_zero : (Fintype.card UnitIndex : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (by simpa using Finset.card_pos.mpr nonempty))
  have count_ne_zero : (count : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt count_pos)
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp

namespace CompleteDesign

/-- All units in the completely randomized experiment. -/
def population (design : CompleteDesign UnitIndex) : {s : Finset UnitIndex // s.Nonempty} :=
  ⟨Finset.univ, Finset.card_pos.mp (by
    rw [Finset.card_univ]
    exact lt_trans design.treated_pos design.treated_lt_card)⟩

variable [MeasurableSpace (UnitIndex → Bool)] [MeasurableSingletonClass (UnitIndex → Bool)]

private theorem htContrast_eq_differenceInMeans_of_counts (design : CompleteDesign UnitIndex)
    (observedOutcome : (UnitIndex → Bool) → UnitIndex → ℝ) (z : UnitIndex → Bool)
    (treated : (Finset.univ.filter (fun i => z i = true)).card = design.treatedCount)
    (control : (Finset.univ.filter (fun i => z i = false)).card = design.controlCount) :
    horvitzThompsonExposureMean design.population design.law (fun z i => z i) true observedOutcome z -
        horvitzThompsonExposureMean design.population design.law (fun z i => z i) false observedOutcome z =
      differenceInMeans observedOutcome z := by
  unfold population differenceInMeans
  rw [horvitzThompson_eq_sampleAssignmentMean _ _ true _ _ _ design.treated_pos treated
      design.law_real_exposureEvent_true,
    horvitzThompson_eq_sampleAssignmentMean _ _ false _ _ _ design.control_pos control
      design.law_real_exposureEvent_false]

/-- At each supported assignment, the difference of the own-assignment Horvitz–Thompson
estimates is the difference of the ordinary sample arm means. -/
theorem horvitzThompsonContrast_eq_differenceInMeans (design : CompleteDesign UnitIndex)
    (observedOutcome : (UnitIndex → Bool) → UnitIndex → ℝ) {z : UnitIndex → Bool}
    (supported : z ∈ design.assignments) :
    horvitzThompsonExposureMean design.population design.law (fun z i => z i) true observedOutcome z -
        horvitzThompsonExposureMean design.population design.law (fun z i => z i) false observedOutcome z =
      differenceInMeans observedOutcome z := by
  obtain ⟨treated, control⟩ := design.fixedCounts_of_mem supported
  exact design.htContrast_eq_differenceInMeans_of_counts observedOutcome z treated control

/-- Under consistency and own-assignment exposure sufficiency, the ordinary difference in means
is unbiased for the finite-population average assignment effect at the fixed state `ω`. -/
theorem integral_differenceInMeans (design : CompleteDesign UnitIndex)
    (response : PotentialOutcomes UnitIndex Bool Treatment Ω ℝ) (ω : Ω)
    (outcomeUnderAssignment : Bool → UnitIndex → ℝ)
    (observedTreatment : (UnitIndex → Bool) → UnitIndex → Treatment)
    (observedOutcome : (UnitIndex → Bool) → UnitIndex → ℝ)
    (consistency : ∀ᵐ z ∂design.law, response.ConsistentAt z ω (observedTreatment z) (observedOutcome z))
    (exposureSufficiency : response.ExposureSufficient ω (fun z i => z i) outcomeUnderAssignment) :
    (∫ z, differenceInMeans observedOutcome z ∂design.law) =
      finitePopulationAverageAssignmentEffect outcomeUnderAssignment := by
  let estimate (arm : Bool) :=
    horvitzThompsonExposureMean design.population design.law (fun z i => z i) arm observedOutcome
  have armIntegral (arm : Bool) :
      (∫ z, estimate arm z ∂design.law) =
        finitePopulationExposureMean design.population outcomeUnderAssignment arm := by
    apply integral_horvitzThompsonExposureMean design.population design.law response ω
      (fun z i => z i) arm outcomeUnderAssignment observedTreatment observedOutcome consistency
      exposureSufficiency
    · intro i _
      exact (Set.toFinite _).measurableSet
    · intro i _
      have population_pos : 0 < (Fintype.card UnitIndex : ℝ) :=
        Nat.cast_pos.mpr (lt_trans design.treated_pos design.treated_lt_card)
      have positiveReal : 0 < design.law.real (exposureEvent (fun z j => z j) arm i) := by
        cases arm
        · rw [design.law_real_exposureEvent_false]
          exact div_pos (Nat.cast_pos.mpr design.control_pos) population_pos
        · rw [design.law_real_exposureEvent_true]
          exact div_pos (Nat.cast_pos.mpr design.treated_pos) population_pos
      exact (ENNReal.toReal_pos_iff.mp positiveReal).1
  have equalEstimator :
      ∀ᵐ z ∂design.law, differenceInMeans observedOutcome z = estimate true z - estimate false z := by
    filter_upwards [design.ae_fixedCounts] with z counts
    exact (design.htContrast_eq_differenceInMeans_of_counts observedOutcome z counts.1 counts.2).symm
  rw [integral_congr_ae equalEstimator,
    integral_sub (Integrable.of_finite (f := estimate true)) (Integrable.of_finite (f := estimate false)),
    armIntegral true, armIntegral false]
  simp only [finitePopulationExposureMean, finitePopulationAverageAssignmentEffect, population,
    Finset.card_univ, Finset.sum_sub_distrib, mul_sub]

end CompleteDesign

end Econometrics.Causal
