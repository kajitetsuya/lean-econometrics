module

public import Mathlib.Data.Set.Defs

/-!
# Identified sets

An observed object determines a fiber of admissible models. The identified set collects
the target values attained by these models.
-/

@[expose] public section

namespace Econometrics.Identification

variable {M O T : Type*}

/-- The target image of the admissible models whose observation is `P`. -/
def identifiedSet (admissible : M → Prop) (observe : M → O) (target : M → T)
    (P : O) : Set T :=
  Set.image target {m | admissible m ∧ observe m = P}

/-- The target is point identified at `P` when its identified set is a singleton. -/
def PointIdentified (admissible : M → Prop) (observe : M → O) (target : M → T)
    (P : O) : Prop :=
  ∃ t, identifiedSet admissible observe target P = {t}

variable {admissible : M → Prop} {observe : M → O} {target : M → T} {P : O} {t : T}

@[simp]
theorem mem_identifiedSet :
    t ∈ identifiedSet admissible observe target P ↔
      ∃ m, admissible m ∧ observe m = P ∧ target m = t := by
  change (∃ m, (admissible m ∧ observe m = P) ∧ target m = t) ↔ _
  constructor
  · rintro ⟨m, ⟨hm, hobs⟩, ht⟩
    exact ⟨m, hm, hobs, ht⟩
  · rintro ⟨m, hm, hobs, ht⟩
    exact ⟨m, ⟨hm, hobs⟩, ht⟩

/-- Observation formulas that agree on admissible models give the same identified set
for every target, including at observations with an empty fiber. -/
theorem identifiedSet_congr_observe (admissible : M → Prop) (target : M → T) (P : O)
    {observe₁ observe₂ : M → O}
    (heq : ∀ m, admissible m → observe₁ m = observe₂ m) :
    identifiedSet admissible observe₁ target P = identifiedSet admissible observe₂ target P := by
  unfold identifiedSet
  apply congrArg (Set.image target)
  ext m
  exact and_congr_right fun hm => by rw [heq m hm]

/-- A compatible model and a common target value on the fiber give point identification. -/
theorem pointIdentified_of_constant (m₀ : M) (hm₀ : admissible m₀) (hobs₀ : observe m₀ = P)
    (hconstant : ∀ m, admissible m → observe m = P → target m = t) :
    PointIdentified admissible observe target P := by
  refine ⟨t, Set.ext fun s => ?_⟩
  change s ∈ identifiedSet admissible observe target P ↔ s = t
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨m, hm, hobs, ht⟩
    exact ht.symm.trans (hconstant m hm hobs)
  · rintro rfl
    exact ⟨m₀, hm₀, hobs₀, hconstant m₀ hm₀ hobs₀⟩

/-- Two compatible models with distinct target values refute point identification. -/
theorem not_pointIdentified_of_ne (m₁ m₂ : M)
    (hm₁ : admissible m₁) (hobs₁ : observe m₁ = P)
    (hm₂ : admissible m₂) (hobs₂ : observe m₂ = P) (hne : target m₁ ≠ target m₂) :
    ¬ PointIdentified admissible observe target P := by
  rintro ⟨s, hs⟩
  have h₁ : target m₁ ∈ identifiedSet admissible observe target P :=
    mem_identifiedSet.mpr ⟨m₁, hm₁, hobs₁, rfl⟩
  have h₂ : target m₂ ∈ identifiedSet admissible observe target P :=
    mem_identifiedSet.mpr ⟨m₂, hm₂, hobs₂, rfl⟩
  rw [hs] at h₁ h₂
  change target m₁ = s at h₁
  change target m₂ = s at h₂
  exact hne (h₁.trans h₂.symm)

/-- An observation with no compatible admissible model fails point identification. -/
theorem not_pointIdentified_of_empty (hempty : ∀ m, admissible m → observe m ≠ P) :
    ¬ PointIdentified admissible observe target P := by
  rintro ⟨s, hs⟩
  have hmem : s ∈ identifiedSet admissible observe target P := by
    rw [hs]
    exact (rfl : s = s)
  obtain ⟨m, hm, hobs, _⟩ := mem_identifiedSet.mp hmem
  exact hempty m hm hobs

end Econometrics.Identification
