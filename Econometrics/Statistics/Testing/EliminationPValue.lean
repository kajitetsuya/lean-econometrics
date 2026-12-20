module

public import Econometrics.Statistics.Testing.Elimination
public import Mathlib.Basic.Real.Basic

/-! # MCS p-values

Hansen, Lunde and Nason (2011), Definition 4 and Theorem 3, pp. 462–463.
-/

@[expose] public section

namespace Econometrics.Statistics.MCS

variable {I : Type*} [DecidableEq I] (p : Finset I → ℝ)
  (pick : Finset I → I) (hpick : ∀ S : Finset I, S.Nonempty → pick S ∈ S)

/-- Definition 4, p. 462. On the full elimination chain determined by
`pick`, take the maximum of raw p-values up to and including the step
selecting `i`. The terminal singleton contributes one. Values for objects
outside the initial family have no interpretation. -/
noncomputable def adjustedP (M : Finset I) (i : I) : ℝ :=
  M.strongInductionOn (p := fun _ => ℝ) fun S ih =>
    if h : 1 < S.card then
      if i = pick S then p S else
        max (p S) (ih (S.erase (pick S)) (Finset.erase_ssubset
          (hpick S (Finset.card_pos.mp (Nat.zero_lt_of_lt h)))))
    else 1

/-- Recursive prefix maximum in Definition 4, p. 462. -/
theorem adjustedP_step (M : Finset I) (i : I) :
    adjustedP p pick hpick M i =
      if 1 < M.card then
        if i = pick M then p M else max (p M) (adjustedP p pick hpick (M.erase (pick M)) i)
      else 1 := by
  unfold adjustedP
  rw [Finset.strongInductionOn_eq]
  split <;> rfl

/-- Hansen, Lunde and Nason (2011), Theorem 3, pp. 462–463. Equality
with the threshold counts as acceptance. The equivalence holds even
for arbitrary real raw scores, with the singleton convention and α ≤ 1. -/
theorem mem_survivors_iff {α : ℝ} (hα : α ≤ 1) {M : Finset I} {i : I} (hi : i ∈ M) :
    i ∈ survivors (fun S => p S < α) pick hpick M ↔ α ≤ adjustedP p pick hpick M i := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rw [survivors_step, adjustedP_step]
    by_cases hc : 1 < M.card
    · rw [ite_eq_left hc]
      by_cases hr : p M < α
      · rw [ite_eq_left (And.intro hc hr)]
        by_cases he : i = pick M
        · rw [ite_eq_left he]
          exact iff_of_false (fun h => (Finset.mem_erase.mp
            (survivors_subset (fun S => p S < α) pick hpick (M.erase (pick M)) h)).1 he)
              (not_le.mpr hr)
        · rw [ite_eq_right he, le_max_iff, or_iff_right (not_le.mpr hr)]
          exact ih _ (Finset.erase_ssubset (hpick M ⟨i, hi⟩)) (Finset.mem_erase.mpr ⟨he, hi⟩)
      · rw [ite_eq_right (fun h : 1 < M.card ∧ p M < α => hr h.2)]
        apply iff_of_true hi
        split
        · exact le_of_not_gt hr
        · exact le_max_of_le_left (le_of_not_gt hr)
    · rw [ite_eq_right (fun h : 1 < M.card ∧ p M < α => hc h.1), ite_eq_right hc]
      exact iff_of_true hi hα

end Econometrics.Statistics.MCS
