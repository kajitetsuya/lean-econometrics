module

import Econometrics.Causal.Randomization.HorvitzThompson
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Three designs using profile-indexed potential outcomes
-/

open MeasureTheory
open scoped ENNReal

namespace Econometrics.Causal.Examples

noncomputable section

section ThreeArmTrial

local instance : MeasurableSpace (Fin 2 → Fin 3) := ⊤

private def trialUnits : {s : Finset (Fin 2) // s.Nonempty} :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

private def trialOutcome (arm : Fin 3) (_ : Fin 2) : ℝ := arm.val

private def trialResponse : PotentialOutcomes (Fin 2) (Fin 3) (Fin 3) Unit ℝ where
  treatmentUnderAssignment z _ := z
  outcomeUnderAssignmentTreatment _ d _ i := trialOutcome (d i) i

/-- The design gives each of the nine profiles the same probability. -/
private def trialDesign : PMF (Fin 2 → Fin 3) :=
  PMF.ofFintype (fun _ => (9 : ℝ≥0∞)⁻¹) (by
    have normalize : (9 : ℝ≥0∞) * (9 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by simp)
    simpa [Finset.sum_const, Fintype.card_fun, nsmul_eq_mul] using normalize)

/-- With perfect compliance and own-arm outcomes, the estimate for each arm is unbiased. -/
example (arm : Fin 3) :
    (∫ z, horvitzThompsonExposureMean trialUnits trialDesign.toMeasure (fun z i => z i) arm
      (fun z => trialResponse.outcomeUnderAssignment z ()) z ∂trialDesign.toMeasure) =
      (arm.val : ℝ) := by
  calc
    _ = finitePopulationExposureMean trialUnits trialOutcome arm := by
      refine integral_horvitzThompsonExposureMean trialUnits trialDesign.toMeasure trialResponse ()
        (fun z i => z i) arm trialOutcome (fun z => z) _ ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall (fun _ => ⟨rfl, rfl⟩)
      · intro z i
        rfl
      · intro i hi
        exact MeasurableSpace.measurableSet_top
      · intro i hi
        let allInArm : Fin 2 → Fin 3 := fun _ => arm
        have contained : {allInArm} ⊆ exposureEvent (fun z j => z j) arm i :=
          Set.singleton_subset_iff.mpr rfl
        have mass : trialDesign.toMeasure {allInArm} = (9 : ℝ≥0∞)⁻¹ :=
          PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top
        refine lt_of_lt_of_le ?_ (measure_mono contained)
        rw [mass]
        exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (by simp))
    _ = _ := by
      norm_num [finitePopulationExposureMean, trialUnits, trialOutcome, Finset.sum_const,
        nsmul_eq_mul, ← mul_assoc]

end ThreeArmTrial

private def encouragementResponse : PotentialOutcomes (Fin 1) Bool (Fin 2) Unit ℝ where
  treatmentUnderAssignment _ _ _ := 0
  outcomeUnderAssignmentTreatment z d _ i := (if z i then 2 else 0) + (d i).val

/-- Encouragement changes the outcome directly. Receipt stays at zero under either assignment,
and a joint intervention changing receipt at fixed assignment has a different outcome contrast. -/
example :
    encouragementResponse.outcomeUnderAssignment (fun _ => true) () 0 -
        encouragementResponse.outcomeUnderAssignment (fun _ => false) () 0 = 2 ∧
    encouragementResponse.treatmentUnderAssignment (fun _ => true) () 0 =
        encouragementResponse.treatmentUnderAssignment (fun _ => false) () 0 ∧
    encouragementResponse.outcomeUnderAssignmentTreatment (fun _ => false) (fun _ => 1) () 0 -
        encouragementResponse.outcomeUnderAssignmentTreatment (fun _ => false) (fun _ => 0) () 0 =
        1 := by
  norm_num [encouragementResponse, PotentialOutcomes.outcomeUnderAssignment]

/-- The two units are connected by one edge, so the other unit is the sole peer. -/
private def networkExposure (z : Bool → Bool) (i : Bool) : Bool × Bool :=
  (z i, z (!i))

private def networkOutcome (exposure : Bool × Bool) (_ : Bool) : ℝ :=
  (if exposure.1 then 1 else 0) + (if exposure.2 then 2 else 0)

private def networkResponse : PotentialOutcomes Bool Bool Bool Unit ℝ where
  treatmentUnderAssignment z _ := z
  outcomeUnderAssignmentTreatment _ d _ i := networkOutcome (d i, d (!i)) i

/-- Own and peer assignments together suffice. Holding own assignment fixed while changing the
peer's assignment can change the outcome. -/
example :
    networkResponse.ExposureSufficient () networkExposure networkOutcome ∧
    ∃ z z' : Bool → Bool, z false = z' false ∧
      networkResponse.outcomeUnderAssignment z () false ≠
        networkResponse.outcomeUnderAssignment z' () false := by
  refine ⟨fun _ _ => rfl, fun _ => false, id, rfl, ?_⟩
  norm_num [networkResponse, networkOutcome, PotentialOutcomes.outcomeUnderAssignment]

end

end Econometrics.Causal.Examples
