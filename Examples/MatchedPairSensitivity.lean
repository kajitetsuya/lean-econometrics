module

import Econometrics.Causal.MatchedPairSensitivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Econometrics.Causal.MatchedPair
open scoped ENNReal

namespace Econometrics.Causal.Examples.PairSensitivity

private def differences (i : Fin 2) : ℝ := if i = 0 then 1 else -2

private theorem rank_zero : signedRankWeight differences 0 = 1 := by
  unfold signedRankWeight
  have hLower : (Finset.univ.filter fun j : Fin 2 =>
      0 < |differences j| ∧ |differences j| < |differences 0|) = ∅ := by
    ext i
    fin_cases i <;> norm_num [differences]
  have hEqual : (Finset.univ.filter fun j : Fin 2 =>
      |differences j| = |differences 0|) = {0} := by
    ext i
    fin_cases i <;> norm_num [differences]
  rw [hLower,hEqual]
  norm_num [differences]

private theorem rank_one : signedRankWeight differences 1 = 2 := by
  unfold signedRankWeight
  have hLower : (Finset.univ.filter fun j : Fin 2 =>
      0 < |differences j| ∧ |differences j| < |differences 1|) = {0} := by
    ext i
    fin_cases i <;> norm_num [differences]
  have hEqual : (Finset.univ.filter fun j : Fin 2 =>
      |differences j| = |differences 1|) = {1} := by
    ext i
    fin_cases i <;> norm_num [differences]
  rw [hLower,hEqual]
  norm_num [differences]

private theorem max_event :
    {x : Fin 2 → Bool | statistic (signedRankWeight differences) (fun _ => true) ≤
      statistic (signedRankWeight differences) x} = Set.univ.pi (fun _ => {true}) := by
  ext x
  have h : (∀ i : Fin 2, x i = true) ↔ x 0 = true ∧ x 1 = true := by
    constructor
    · intro h
      exact ⟨h 0,h 1⟩
    · intro h i
      fin_cases i
      · exact h.1
      · exact h.2
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_singleton_iff, h, statistic, Fin.sum_univ_succ, Fin.sum_univ_zero]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> norm_num [h₀,h₁,rank_zero,rank_one]

private theorem maximal_pvalue (Γ : ℝ) (hΓ : 1 ≤ Γ) :
    upperPValue (signedRankWeight differences) Γ hΓ (fun _ => true) = (Γ / (1 + Γ)) ^ 2 := by
  have hCoin : (coin (upperChance Γ hΓ)).real {true} = Γ / (1 + Γ) := by
    rw [coin, bernoulliMeasure_real_apply_of_mem_of_notMem (upperChance Γ hΓ)
      (measurableSet_singleton _) (by simp) (by simp)]
    rfl
  unfold upperPValue Econometrics.Statistics.randomizationPValue
  rw [max_event,measureReal_def,assignmentLaw,Measure.pi_pi]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,ENNReal.toReal_mul]
  change (coin (upperChance Γ hΓ)).real {true} * (coin (upperChance Γ hΓ)).real {true} = _
  rw [hCoin,pow_two]

/-- Treating the higher outcomes in both pairs gives upper tail one quarter
under fair assignment and four ninths at sensitivity parameter two. -/
example :
    upperPValue (signedRankWeight differences) 1 le_rfl (fun _ => true) = 1/4 ∧
      upperPValue (signedRankWeight differences) 2 (by norm_num) (fun _ => true) = 4/9 := by
  constructor
  · rw [maximal_pvalue]
    norm_num
  · rw [maximal_pvalue]
    norm_num

example (p : Fin 2 → Chance) (h : OddsBound p 1) (i : Fin 2) :
    (p i : ℝ) = 1/2 :=
  chance_eq_half_of_oddsBound_one p h i

end Econometrics.Causal.Examples.PairSensitivity
