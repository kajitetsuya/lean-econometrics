module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

/-! # Sequential elimination on a finite family

Hansen, Lunde and Nason (2011), Definition 2 and Theorem 1, pp. 459–460.
All inputs are evaluated on the same realization of the data.
-/

@[expose] public section

namespace Econometrics.Statistics.MCS

open scoped Classical

variable {I : Type*} [DecidableEq I] (reject : Finset I → Prop)
  (pick : Finset I → I) (hpick : ∀ S : Finset I, S.Nonempty → pick S ∈ S)

/-- Hansen, Lunde and Nason (2011), Definition 2, p. 459. The fixed selector
includes tie breaking. A singleton survives unconditionally (p. 460).
The empty input is extended by returning the empty set. -/
noncomputable def survivors (M : Finset I) : Finset I :=
  M.strongInductionOn (p := fun _ => Finset I) fun S ih =>
    if h : 1 < S.card ∧ reject S then
      ih (S.erase (pick S)) (Finset.erase_ssubset (hpick S
        (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))))
    else S

/-- One iteration of Definition 2, Hansen, Lunde and Nason (2011), p. 459. -/
theorem survivors_step (M : Finset I) :
    survivors reject pick hpick M = if 1 < M.card ∧ reject M then
      survivors reject pick hpick (M.erase (pick M)) else M := by
  unfold survivors
  rw [Finset.strongInductionOn_eq]
  split <;> rfl

/-- Local consequence of Definition 2 (p. 459). No model is added. -/
theorem survivors_subset (M : Finset I) : survivors reject pick hpick M ⊆ M := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rw [survivors_step]
    split
    · rename_i h
      exact (ih _ (Finset.erase_ssubset (hpick M
        (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))))).trans (Finset.erase_subset _ _)
    · exact Finset.Subset.refl _

/-- Last survivor convention in Hansen, Lunde and Nason (2011), Corollary 1,
p. 460, expressed as a deterministic invariant of Definition 2. -/
theorem survivors_nonempty {M : Finset I} (hM : M.Nonempty) :
    (survivors reject pick hpick M).Nonempty := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rw [survivors_step]
    split
    · rename_i h
      apply ih _ (Finset.erase_ssubset (hpick M hM))
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hpick M hM)]
      exact Nat.sub_pos_of_lt h.1
    · exact hM

/-- Deterministic implication for Theorem 1(i), Hansen, Lunde and Nason
(2011), p. 459. Only rejected strict supersets need a safe deletion. -/
theorem coverage {G M : Finset I} (hG : G.Nonempty) (hGM : G ⊆ M)
    (ha : ¬ reject G)
    (hs : ∀ S : Finset I, G ⊂ S → S ⊆ M → reject S → pick S ∉ G) :
    G ⊆ survivors reject pick hpick M := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rw [survivors_step]
    split
    · rename_i h
      have hlt : G ⊂ M := ⟨hGM, fun hMG => ha ((Finset.Subset.antisymm hMG hGM) ▸ h.2)⟩
      apply ih _ (Finset.erase_ssubset (hpick M (hG.mono hGM)))
      · exact Finset.subset_erase.mpr ⟨hGM, hs M hlt (Finset.Subset.refl _) h.2⟩
      · exact fun S hg hm => hs S hg (hm.trans (Finset.erase_subset _ _))
    · exact hGM

/-- Deterministic implication for Theorem 1(ii), Hansen, Lunde and Nason
(2011), p. 459. After reaching the good set, further deletions are harmless
for this inclusion, even if the test rejects the good set. -/
theorem exclusion {G M : Finset I} (hG : G.Nonempty) (hGM : G ⊆ M)
    (hr : ∀ S : Finset I, G ⊂ S → S ⊆ M → reject S)
    (hs : ∀ S : Finset I, G ⊂ S → S ⊆ M → pick S ∉ G) :
    survivors reject pick hpick M ⊆ G := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases hMG : M ⊆ G
    · exact (survivors_subset reject pick hpick M).trans hMG
    have hlt : G ⊂ M := ⟨hGM, hMG⟩
    have hc : 1 < M.card :=
      lt_of_le_of_lt (Finset.card_pos.mpr hG) (Finset.card_lt_card hlt)
    rw [survivors_step, ite_eq_left ⟨hc, hr M hlt (Finset.Subset.refl _)⟩]
    apply ih _ (Finset.erase_ssubset (hpick M (hG.mono hGM)))
    · exact Finset.subset_erase.mpr ⟨hGM, hs M hlt (Finset.Subset.refl _)⟩
    · exact fun S hg hm => hr S hg (hm.trans (Finset.erase_subset _ _))
    · exact fun S hg hm => hs S hg (hm.trans (Finset.erase_subset _ _))

end Econometrics.Statistics.MCS
