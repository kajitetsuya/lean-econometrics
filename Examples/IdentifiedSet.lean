module

import Econometrics.Identification.IdentifiedSet

/-!
# Identification with a deterministic treated outcome

Every unit receives treatment, so the observed law is a point mass indexed by the treated
outcome. The target is the untreated outcome. Admissibility requires the treated outcome to
be at most one and at least as large as the untreated outcome.
-/

namespace Econometrics.Identification.Examples

private structure Model where
  untreatedOutcome : Nat
  treatedOutcome : Nat

private def admissible (model : Model) : Prop :=
  model.untreatedOutcome ≤ model.treatedOutcome ∧ model.treatedOutcome ≤ 1

private def observe (model : Model) : Nat := model.treatedOutcome

private def target (model : Model) : Nat := model.untreatedOutcome

/-- A treated outcome of zero forces the untreated outcome to be zero. -/
example : identifiedSet admissible observe target 0 = {0} := by
  ext t
  change t ∈ identifiedSet admissible observe target 0 ↔ t = 0
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨model, hadm, hobs, htarget⟩
    change model.treatedOutcome = 0 at hobs
    have hzero : target model = 0 :=
      Nat.eq_zero_of_le_zero (hobs ▸ hadm.1)
    exact htarget.symm.trans hzero
  · rintro rfl
    exact ⟨⟨0, 0⟩, ⟨Nat.le_refl 0, Nat.zero_le 1⟩, rfl, rfl⟩

/-- With a treated outcome of one, both untreated outcomes are attainable. -/
example :
    0 ∈ identifiedSet admissible observe target 1 ∧
      1 ∈ identifiedSet admissible observe target 1 ∧
      ¬ PointIdentified admissible observe target 1 := by
  let low : Model := ⟨0, 1⟩
  let high : Model := ⟨1, 1⟩
  have hlow : admissible low := ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  have hhigh : admissible high := ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  refine ⟨mem_identifiedSet.mpr ⟨low, hlow, rfl, rfl⟩,
    mem_identifiedSet.mpr ⟨high, hhigh, rfl, rfl⟩, ?_⟩
  exact not_pointIdentified_of_ne low high hlow rfl hhigh rfl (by decide : (0 : Nat) ≠ 1)

/-- A treated outcome of two is incompatible with admissibility. -/
example : ¬ PointIdentified admissible observe target 2 := by
  apply not_pointIdentified_of_empty
  intro model hadm hobs
  change model.treatedOutcome = 2 at hobs
  have hle : 2 ≤ (1 : Nat) := hobs ▸ hadm.2
  exact (by decide : ¬ (2 : Nat) ≤ 1) hle

end Econometrics.Identification.Examples
