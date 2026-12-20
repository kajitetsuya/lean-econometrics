module

import Econometrics.Statistics.Testing.SequentialInversion
import Mathlib.Tactic

/-! # Retention up to the first rejected time -/

open MeasureTheory Econometrics.Statistics.Sequential
open scoped NNReal ENNReal ProbabilityTheory

namespace Econometrics.Examples.SequentialInversion

def path (θ : Bool) (n : ℕ) (_ : Unit) : ℝ :=
  if θ then 1 else if n = 0 then 1 else 2

theorem initial_set : confidenceSet path 2 0 () = Set.univ := by
  ext θ
  cases θ <;> simp [confidenceSet, crossesBy, path]

theorem after_first_crossing : confidenceSet path 2 1 () = {true} := by
  ext θ
  cases θ
  · simp only [confidenceSet, crossesBy, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Bool.false_eq_true, iff_false, not_not]
    exact ⟨1, le_rfl, by norm_num [path]⟩
  · simp [confidenceSet, crossesBy, path]

theorem retained_at_stopping_time {m : MeasurableSpace Unit} {μ : Measure Unit}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (τ : Unit → ℕ) :
    μ {ω | true ∉ confidenceSet path 2 (τ ω) ω} ≤ (1 / 2 : ℝ≥0∞) := by
  have hpath : path true = fun _ _ => (1 : ℝ) := rfl
  have hm : Supermartingale (path true) ℱ μ := by
    rw [hpath]
    exact (martingale_const ℱ μ (1 : ℝ)).supermartingale
  have h := stopped_miscoverage_le path true hm (by simp [path]) (by simp [path])
    (b := 2) (by norm_num) τ
  simpa [one_div] using h

end Econometrics.Examples.SequentialInversion
