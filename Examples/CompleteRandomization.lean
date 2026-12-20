module

import Econometrics.Causal.Randomization.DifferenceInMeans
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Completely randomized trials
-/

open MeasureTheory

namespace Econometrics.Causal.Examples

local instance : MeasurableSpace (Fin 4 → Bool) := ⊤

private def balancedDesign : CompleteDesign (Fin 4) where
  treatedCount := 2
  treated_pos := by decide
  treated_lt_card := by decide

/-- With two treated units among four, each unit has assignment probability one half. -/
example (i : Fin 4) :
    balancedDesign.law.real (exposureEvent (fun z j => z j) true i) = (1 : ℝ) / 2 := by
  rw [balancedDesign.law_real_exposureEvent_true]
  norm_num [balancedDesign]

local instance : MeasurableSpace (Fin 3 → Bool) := ⊤

private def unequalDesign : CompleteDesign (Fin 3) where
  treatedCount := 1
  treated_pos := by decide
  treated_lt_card := by decide

private def assignmentOutcome (arm : Bool) (i : Fin 3) : ℝ :=
  if arm then (i.val : ℝ) + 2 else 1

private def assignmentResponse : PotentialOutcomes (Fin 3) Bool Unit Unit ℝ where
  treatmentUnderAssignment _ _ _ := ()
  outcomeUnderAssignmentTreatment z _ _ i := assignmentOutcome (z i) i

/-- One treated unit and two control units give expected difference in means 2 for this
assignment-response schedule. Receipt is constant, while assignment changes the outcome. -/
example : (∫ z, differenceInMeans (fun z i => assignmentOutcome (z i) i) z ∂unequalDesign.law) = 2 := by
  calc
    _ = finitePopulationAverageAssignmentEffect assignmentOutcome :=
      unequalDesign.integral_differenceInMeans assignmentResponse () assignmentOutcome
        (fun _ _ => ()) (fun z i => assignmentOutcome (z i) i)
        (Filter.Eventually.of_forall (fun _ => ⟨rfl, rfl⟩)) (fun _ _ => rfl)
    _ = _ := by
      norm_num [finitePopulationAverageAssignmentEffect, assignmentOutcome, Fin.sum_univ_succ]

end Econometrics.Causal.Examples
