import Econometrics
import EconometricsExamples.BinaryIVBounds

/-!
# Sharp binary-IV bounds for one randomized trial

The response-type distribution is shared across the eight observed cells and the target.
The trial allows all 16 types, including defiers. Independence gives the product joint mass
`encouragement.mass z * m t`. Both arm probabilities are positive, so conditioning on an arm
cancels its probability. Consistency says receipt is `receipt t z`. Exclusion and consistency
give the observed outcome `outcome t (receipt t z)` in each cell.
-/

open Econometrics.Identification
open Econometrics.Causal.BinaryIVBounds
open Econometrics.Causal.BinaryIVBounds.Examples
open scoped BigOperators

namespace Walkthrough.BinaryEncouragement

noncomputable section

/-- Encourage with probability one third and assign control with probability two thirds. -/
def encouragement : Encouragement where
  mass z := if z then 1 / 3 else 2 / 3
  mass_pos z := by cases z <;> norm_num
  mass_sum := by norm_num [Fintype.sum_bool]

/-- One response-type law must produce all cells and the proposed ATE. -/
theorem trial_one_law_iff (a : ℝ) :
    a ∈ identifiedSet Simplex encouragement.conditionalTable ate trialTable ↔
      ∃ m, Simplex m ∧
        (∀ z d y, encouragement.conditionalTable m z d y = trialTable z d y) ∧ ate m = a := by
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨m, hm, hObs, hAte⟩
    exact ⟨m, hm, fun z d y => congrFun (congrFun (congrFun hObs z) d) y, hAte⟩
  · rintro ⟨m, hm, hObs, hAte⟩
    exact ⟨m, hm, funext fun z => funext fun d => funext (hObs z d), hAte⟩

/-- Compactness attains the LP extrema and mixtures fill the interval between them. -/
theorem trial_ate_interval :
    identifiedSet Simplex encouragement.conditionalTable ate trialTable = Set.Icc (1 / 2 : ℝ) 1 := by
  rw [identifiedSet_conditionalTable_eq_Icc encouragement trialTable trial_feasible,
    trial_ate_extrema.1, trial_ate_extrema.2]

/-- Both endpoints and the interior value three quarters have compatible response-type laws. -/
theorem trial_ate_values_attained :
    ∀ a ∈ ({(1 / 2 : ℝ), 1, 3 / 4} : Set ℝ),
      ∃ m, Simplex m ∧ encouragement.conditionalTable m = trialTable ∧ ate m = a := by
  intro a ha
  apply mem_identifiedSet.mp
  rw [trial_ate_interval]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num [Set.mem_Icc]

/-- The two different attainable endpoint values refute point identification of the ATE. -/
theorem trial_ate_not_pointIdentified :
    ¬ PointIdentified Simplex encouragement.conditionalTable ate trialTable := by
  obtain ⟨a, ha, haObs, haVal⟩ := trial_ate_values_attained (1 / 2) (by simp)
  obtain ⟨b, hb, hbObs, hbVal⟩ := trial_ate_values_attained 1 (by simp)
  exact not_pointIdentified_of_ne a b ha haObs hb hbObs (by rw [haVal, hbVal]; norm_num)

/-- The outcome cannot change across arms when everyone remains untreated. -/
theorem incompatible_ate_empty :
    identifiedSet Simplex encouragement.conditionalTable ate incompatibleTable = ∅ := by
  rw [identifiedSet_conditionalTable]
  exact incompatible_ate_identifiedSet

/-- The latent population share that receives treatment under both assignments. -/
def alwaysTakerShare (m : Mass) : ℝ :=
  ∑ t, if receipt t false = true ∧ receipt t true = true then m t else 0

private theorem alwaysTakerShare_eq_zero (m : Mass) (hm : Simplex m)
    (hObs : observed m = trialTable) : alwaysTakerShare m = 0 := by
  unfold alwaysTakerShare
  apply Finset.sum_eq_zero
  intro t _
  split
  · rename_i ht
    exact trial_mass_zero_of_treated_in_control hm hObs t ht.1
  · rfl

/-- The same trial point identifies the always-taker share at zero. -/
theorem trial_alwaysTakerShare_identifiedSet :
    identifiedSet Simplex encouragement.conditionalTable alwaysTakerShare trialTable = {0} := by
  rw [identifiedSet_congr_observe Simplex alwaysTakerShare trialTable
    (fun m hm => encouragement.conditionalTable_eq_observed m hm)]
  ext a
  rw [mem_identifiedSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm, hObs, hShare⟩
    exact hShare.symm.trans (alwaysTakerShare_eq_zero m hm hObs)
  · rintro rfl
    obtain ⟨m, hm, hObs⟩ := trial_feasible
    exact ⟨m, hm, hObs, alwaysTakerShare_eq_zero m hm hObs⟩

theorem trial_alwaysTakerShare_pointIdentified :
    PointIdentified Simplex encouragement.conditionalTable alwaysTakerShare trialTable :=
  ⟨0, trial_alwaysTakerShare_identifiedSet⟩

end

end Walkthrough.BinaryEncouragement
