module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Basic.Real.Basic

/-!
# Linear moment identification

A compatible coefficient anchors the observational fiber of a linear moment equation.
Every other compatible coefficient differs from it by an element of the kernel.
-/

@[expose] public section

namespace Econometrics.Identification

variable {B O T : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup O] [Module ℝ O]

/-- Given one solution, compatibility is equivalent to a kernel difference. -/
theorem linearMoment_eq_iff_sub_mem_ker (A : B →ₗ[ℝ] O) {b : O} {β₀ β : B}
    (h₀ : A β₀ = b) : A β = b ↔ β - β₀ ∈ A.ker := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, h₀]

/-- Adding a kernel vector to a solution gives an attainable coefficient. -/
theorem linearMoment_add_mem_ker (A : B →ₗ[ℝ] O) {b : O} {β₀ k : B}
    (h₀ : A β₀ = b) (hk : k ∈ A.ker) :
    β₀ + k ∈ identifiedSet (fun _ => True) A id b := by
  refine mem_identifiedSet.mpr ⟨β₀ + k, trivial, ?_, rfl⟩
  rw [map_add, LinearMap.mem_ker.mp hk, add_zero, h₀]

/-- A right-hand side outside the range has an empty identified set for every target. -/
theorem identifiedSet_eq_empty_of_notMem_range (A : B →ₗ[ℝ] O) (target : B → T) {b : O}
    (hb : b ∉ A.range) : identifiedSet (fun _ => True) A target b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨β, _, hβ, _⟩ := mem_identifiedSet.mp ht
  exact hb (LinearMap.mem_range.mpr ⟨β, hβ⟩)

variable [AddCommGroup T] [Module ℝ T]

/-- A linear target is point identified exactly when it vanishes on the moment kernel. -/
theorem pointIdentified_linearMap_iff_ker_le (A : B →ₗ[ℝ] O) (L : B →ₗ[ℝ] T)
    {b : O} {β₀ : B} (h₀ : A β₀ = b) :
    PointIdentified (fun _ => True) A L b ↔ A.ker ≤ L.ker := by
  constructor
  · rintro ⟨t, ht⟩ k hk
    have hshift : A (β₀ + k) = b := by
      rw [map_add, LinearMap.mem_ker.mp hk, add_zero, h₀]
    have hm₀ : L β₀ ∈ identifiedSet (fun _ => True) A L b :=
      mem_identifiedSet.mpr ⟨β₀, trivial, h₀, rfl⟩
    have hm₁ : L (β₀ + k) ∈ identifiedSet (fun _ => True) A L b :=
      mem_identifiedSet.mpr ⟨β₀ + k, trivial, hshift, rfl⟩
    rw [ht] at hm₀ hm₁
    change L β₀ = t at hm₀
    change L (β₀ + k) = t at hm₁
    rw [LinearMap.mem_ker]
    have hadd := hm₁.trans hm₀.symm
    rw [map_add] at hadd
    exact add_left_cancel (hadd.trans (add_zero (L β₀)).symm)
  · intro hker
    refine pointIdentified_of_constant β₀ trivial h₀ (t := L β₀) ?_
    intro β _ hβ
    have hk := LinearMap.mem_ker.mp (hker ((linearMoment_eq_iff_sub_mem_ker A h₀).mp hβ))
    rw [map_sub] at hk
    exact sub_eq_zero.mp hk

/-- A solvable linear moment equation identifies the coefficient exactly when its kernel is zero. -/
theorem pointIdentified_coefficient_iff_ker_eq_bot (A : B →ₗ[ℝ] O) {b : O} {β₀ : B}
    (h₀ : A β₀ = b) : PointIdentified (fun _ => True) A id b ↔ A.ker = ⊥ := by
  change PointIdentified (fun _ => True) A (LinearMap.id : B →ₗ[ℝ] B) b ↔ A.ker = ⊥
  rw [pointIdentified_linearMap_iff_ker_le A LinearMap.id h₀, LinearMap.ker_id, le_bot_iff]

end Econometrics.Identification
