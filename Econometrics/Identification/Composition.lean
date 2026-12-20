module

import Mathlib.Data.Set.Basic
public import Econometrics.Identification.IdentifiedSet

/-! # Transfer between observational models with a common target type -/

@[expose] public section

namespace Econometrics.Identification

variable {M N O P T : Type*} {A : M → Prop} {B : N → Prop}
  {g : M → O} {h : N → P} {t : M → T} {s : N → T} {p : O} {q : P}

/-- A target-preserving reduction transfers valid bounds back to the original model. -/
theorem identifiedSet_subset_of_realize
    (f : ∀ m, A m → g m = p → ∃ n, B n ∧ h n = q ∧ s n = t m) :
    identifiedSet A g t p ⊆ identifiedSet B h s q := by
  intro x hx
  obtain ⟨m, ha, hg, rfl⟩ := mem_identifiedSet.mp hx
  exact mem_identifiedSet.mpr (f m ha hg)

/-- Equality requires realization of values in both directions, even when the
intermediate object is identified. Neither realization has to be unique. -/
theorem identifiedSet_eq_of_realize
    (f : ∀ m, A m → g m = p → ∃ n, B n ∧ h n = q ∧ s n = t m)
    (r : ∀ n, B n → h n = q → ∃ m, A m ∧ g m = p ∧ t m = s n) :
    identifiedSet A g t p = identifiedSet B h s q :=
  Set.Subset.antisymm (identifiedSet_subset_of_realize f) (identifiedSet_subset_of_realize r)

/-- Transform attainable values using a factorization valid only on the observed fiber. -/
theorem identifiedSet_eq_image_of_factor {U : Type*} {u : M → U} {f : T → U}
    (hf : ∀ m, A m → g m = p → u m = f (t m)) :
    identifiedSet A g u p = f '' identifiedSet A g t p := by
  ext x
  constructor
  · intro hx
    obtain ⟨m, ha, hg, rfl⟩ := mem_identifiedSet.mp hx
    exact ⟨_, mem_identifiedSet.mpr ⟨m, ha, hg, rfl⟩, (hf m ha hg).symm⟩
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨m, ha, hg, rfl⟩ := mem_identifiedSet.mp hy
    exact mem_identifiedSet.mpr ⟨m, ha, hg, hf m ha hg⟩

/-- Algebraic normalization. A conditional interpretation requires a positive denominator. -/
theorem identifiedSet_div_of_constant {R : Type*} [Div R] {t d : M → R} {c : R}
    (hd : ∀ m, A m → g m = p → d m = c) :
    identifiedSet A g (fun m => t m / d m) p = (fun x => x / c) '' identifiedSet A g t p :=
  identifiedSet_eq_image_of_factor fun m ha hg => congrArg (fun r => t m / r) (hd m ha hg)

end Econometrics.Identification
