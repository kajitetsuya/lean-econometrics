module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-! # Attainment and approximation for scalar identified sets -/

@[expose] public section

namespace Econometrics.Identification

open Set

variable {S : Set ℝ} {l u : ℝ}

/-- Approximation by feasible values characterizes sharpness of a valid upper bound. -/
theorem isLUB_iff_approx (hu : u ∈ upperBounds S) :
    IsLUB S u ↔ ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, u - ε < x := by
  refine ⟨fun h ε he => (lt_isLUB_iff h).mp (by linarith), fun h => ⟨hu, ?_⟩⟩
  intro b hb
  by_contra! hlt
  obtain ⟨x, hx, hgt⟩ := h (u - b) (by linarith)
  linarith [hb hx]

/-- Lower sharpness requires feasible values arbitrarily close from above. -/
theorem isGLB_iff_approx (hl : l ∈ lowerBounds S) :
    IsGLB S l ↔ ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, x < l + ε := by
  refine ⟨fun h ε he => (isGLB_lt_iff h).mp (by linarith), fun h => ⟨hl, ?_⟩⟩
  intro b hb
  by_contra! hlt
  obtain ⟨x, hx, hlt'⟩ := h (b - l) (by linarith)
  linarith [hb hx]

/-- It suffices to realize interpolated targets. Models need no vector space structure. -/
theorem ordConnected_of_mix
    (mix : ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1-r)*x + r*y ∈ S) :
    OrdConnected S := by
  apply convex_iff_ordConnected.mp
  intro x hx y hy a b ha hb hab
  rw [show a = 1 - b by linarith]
  exact mix x hx y hy b hb (by linarith)

/-- Two attained extrema suffice for the exact closed interval. -/
theorem eq_Icc_of_attained (hc : OrdConnected S) (hl : IsLeast S l)
    (hu : IsGreatest S u) : S = Icc l u :=
  Subset.antisymm (fun _ hx => ⟨hl.2 hx, hu.2 hx⟩) (hc.out hl.1 hu.1)

/-- Every value strictly between sharp endpoints is attainable. -/
theorem Ioo_subset_of_sharp (hc : OrdConnected S) (hl : IsGLB S l)
    (hu : IsLUB S u) : Ioo l u ⊆ S := by
  rintro x ⟨hx, hy⟩
  obtain ⟨a, ha, hax⟩ := (isGLB_lt_iff hl).mp hx
  obtain ⟨b, hb, hxb⟩ := (lt_isLUB_iff hu).mp hy
  exact hc.out ha hb ⟨hax.le, hxb.le⟩

theorem eq_Ico_of_unattained_sup (hc : OrdConnected S) (hl : IsLeast S l)
    (hu : IsLUB S u) (hne : u ∉ S) : S = Ico l u := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨hl.2 hx, lt_of_le_of_ne (hu.1 hx) (fun e => hne (e ▸ hx))⟩
  · rintro x ⟨hx, hy⟩
    rcases hx.eq_or_lt with rfl | h
    · exact hl.1
    exact Ioo_subset_of_sharp hc hl.isGLB hu ⟨h, hy⟩

theorem eq_Ioc_of_unattained_inf (hc : OrdConnected S) (hl : IsGLB S l)
    (hu : IsGreatest S u) (hne : l ∉ S) : S = Ioc l u := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨lt_of_le_of_ne (hl.1 hx) (fun e => hne (e.symm ▸ hx)), hu.2 hx⟩
  · rintro x ⟨hx, hy⟩
    rcases hy.eq_or_lt with rfl | h
    · exact hu.1
    exact Ioo_subset_of_sharp hc hl hu.isLUB ⟨hx, h⟩

theorem eq_Ioo_of_unattained (hc : OrdConnected S) (hl : IsGLB S l)
    (hu : IsLUB S u) (hlo : l ∉ S) (hhi : u ∉ S) : S = Ioo l u := by
  refine Subset.antisymm ?_ (Ioo_subset_of_sharp hc hl hu)
  intro x hx
  exact ⟨lt_of_le_of_ne (hl.1 hx) (fun e => hlo (e.symm ▸ hx)),
    lt_of_le_of_ne (hu.1 hx) (fun e => hhi (e ▸ hx))⟩

/-- Sharp bounds determine the closure even if either endpoint is missing. -/
theorem closure_eq_Icc_of_sharp (hc : OrdConnected S) (hne : S.Nonempty)
    (hl : IsGLB S l) (hu : IsLUB S u) : closure S = Icc l u := by
  refine Subset.antisymm (closure_minimal (fun _ hx => ⟨hl.1 hx, hu.1 hx⟩) isClosed_Icc) ?_
  rintro x ⟨hx, hy⟩
  rcases hx.eq_or_lt with rfl | h
  · exact hl.mem_closure hne
  rcases hy.eq_or_lt with rfl | h'
  · exact hu.mem_closure hne
  exact subset_closure (Ioo_subset_of_sharp hc hl hu ⟨h, h'⟩)

/-- Coincident valid bounds suffice once there is a feasible model. -/
theorem pointIdentified_of_bounds {M O : Type*} {A : M → Prop} {g : M → O}
    {t : M → ℝ} {p : O} (hne : (identifiedSet A g t p).Nonempty)
    (hl : l ∈ lowerBounds (identifiedSet A g t p))
    (hu : l ∈ upperBounds (identifiedSet A g t p)) : PointIdentified A g t p := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨l, Subset.antisymm (fun y hy => mem_singleton_iff.mpr (le_antisymm (hu hy) (hl hy))) ?_⟩
  exact singleton_subset_iff.mpr ((le_antisymm (hu hx) (hl hx)) ▸ hx)

end Econometrics.Identification
