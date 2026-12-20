module

import Econometrics.Causal.BinaryLATE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Random encouragement with noncompliance
-/

open scoped BigOperators

namespace Econometrics.Causal.BinaryLATE.Examples

private def receipt (active : Bool) (u : Fin 3) (z : Bool) : Bool :=
  if u = 0 then false else if u = 1 then active && z else true

private def treatmentEffect (u : Fin 3) : ℝ :=
  if u = 0 then 0 else if u = 1 then 3 else 9

private noncomputable def trial (active : Bool) : Model (Fin 3) where
  mass _ := 1 / 3
  mass_nonneg _ := by norm_num
  mass_sum := by norm_num [Fin.sum_univ_succ]
  encouragementMass _ := 1 / 2
  encouragementMass_nonneg _ := by norm_num
  encouragementMass_sum := by norm_num [Fintype.sum_bool]
  treatment := receipt active
  outcome u _ d := (u.val : ℝ) + if d then treatmentEffect u else 0

private theorem trial_positive (active : Bool) : (trial active).PositiveEncouragement := by
  intro z
  norm_num [trial]

private theorem trial_monotone (active : Bool) : (trial active).Monotone := by
  intro u
  cases active <;> fin_cases u <;> decide

private theorem trial_exclusion (active : Bool) : (trial active).Exclusion :=
  fun _ _ => rfl

private theorem trial_ate (active : Bool) :
    (∑ u, (trial active).mass u *
      ((trial active).outcome u false true - (trial active).outcome u false false)) = 4 := by
  norm_num [trial, treatmentEffect, Fin.sum_univ_succ]

private theorem positive_complier_mass : (trial true).complierMass = 1 / 3 := by
  norm_num [Model.complierMass, Model.complierWeight, trial, receipt, Fin.sum_univ_succ]

private theorem positive_complier_moment : (trial true).complierMoment = 1 := by
  norm_num [Model.complierMoment, Model.complierWeight, trial, receipt, treatmentEffect,
    Fin.sum_univ_succ]

/-- A never-taker, a complier, and an always-taker each have population mass one third.
The Wald ratio recovers the complier's effect of three. The population average effect is four. -/
example :
    (trial true).observedMoments.firstStage = 1 / 3 ∧
    (trial true).observedMoments.reducedForm = 1 ∧
    (trial true).observedMoments.wald = 3 ∧
    (trial true).complierMean = 3 ∧
    (∑ u, (trial true).mass u *
      ((trial true).outcome u false true - (trial true).outcome u false false)) = 4 := by
  have hMass : 0 < (trial true).complierMass := by rw [positive_complier_mass]; norm_num
  have mean : (trial true).complierMean = 3 := by
    rw [Model.complierMean, positive_complier_moment, positive_complier_mass]
    norm_num
  exact ⟨((trial true).firstStage_eq_complierMass (trial_positive true) (trial_monotone true)).trans
      positive_complier_mass,
    ((trial true).reducedForm_eq_complierMoment (trial_positive true) (trial_monotone true)
      (trial_exclusion true)).trans positive_complier_moment,
    ((trial true).wald_eq_complierMean (trial_positive true) (trial_monotone true)
      (trial_exclusion true) hMass).trans mean, mean, trial_ate true⟩

/-- Making the complier a never-taker preserves positive encouragement probabilities,
monotonicity, and exclusion. The observed first stage is zero, so the Wald denominator fails
the positivity condition. -/
example :
    (trial false).PositiveEncouragement ∧ (trial false).Monotone ∧ (trial false).Exclusion ∧
    (trial false).observedMoments.firstStage = 0 ∧ ¬ 0 < (trial false).complierMass := by
  have mass : (trial false).complierMass = 0 := by
    norm_num [Model.complierMass, Model.complierWeight, trial, receipt, Fin.sum_univ_succ]
  refine ⟨trial_positive false, trial_monotone false, trial_exclusion false, ?_, ?_⟩
  · rw [(trial false).firstStage_eq_complierMass (trial_positive false) (trial_monotone false), mass]
  · rw [mass]; exact lt_irrefl 0

end Econometrics.Causal.BinaryLATE.Examples
