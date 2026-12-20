module

import Econometrics.Statistics.Testing.BernoulliMixture
import Mathlib.Tactic

/-! # A two-component mixture along two successes -/

open Econometrics.Statistics.Sequential

namespace Econometrics.Examples.BernoulliMixture

private noncomputable def w (_ : Fin 2) : ℝ := 1 / 2
private noncomputable def q (j : Fin 2) : ℝ := if j = 0 then 1 / 4 else 3 / 4
private def successes (_ : ℕ) (_ : Unit) : ℝ := 1
private def failures (_ : ℕ) (_ : Unit) : ℝ := 0

theorem interior_after_one : bernoulliMixture w q (1 / 2) successes 1 () = 1 := by
  norm_num [bernoulliMixture, bernoulliRatio, w, q, successes, Fin.sum_univ_two]

theorem interior_after_two : bernoulliMixture w q (1 / 2) successes 2 () = 5 / 4 := by
  norm_num [bernoulliMixture, bernoulliRatio, w, q, successes, Fin.sum_univ_two,
    Finset.prod_range_succ]

theorem lower_endpoint_on_support : bernoulliMixture w q 0 failures 2 () = 5 / 16 := by
  norm_num [bernoulliMixture, bernoulliRatio, w, q, failures, Fin.sum_univ_two,
    Finset.prod_range_succ]

theorem upper_endpoint_on_support : bernoulliMixture w q 1 successes 2 () = 5 / 16 := by
  norm_num [bernoulliMixture, bernoulliRatio, w, q, successes, Fin.sum_univ_two,
    Finset.prod_range_succ]

theorem crossing_excludes_half :
    (1 / 2 : ℝ) ∉ confidenceSet (fun p => bernoulliMixture w q p successes) (5 / 4) 2 () := by
  intro h
  apply h
  refine ⟨2, le_rfl, ?_⟩
  change 5 / 4 ≤ bernoulliMixture w q (1 / 2) successes 2 ()
  rw [interior_after_two]

theorem success_excludes_zero : (0 : ℝ) ∉ bernoulliConfidenceSet w q successes 5 1 () := by
  intro h
  have hzero := h.2.1 rfl 0 (by decide)
  norm_num [successes] at hzero

theorem failure_excludes_one : (1 : ℝ) ∉ bernoulliConfidenceSet w q failures 5 1 () := by
  intro h
  have hone := h.2.2.1 rfl 0 (by decide)
  norm_num [failures] at hone

end Econometrics.Examples.BernoulliMixture
