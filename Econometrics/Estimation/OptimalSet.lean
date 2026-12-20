module

public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # All optimal alternatives in a finite comparison
Hansen, Lunde and Nason (2011), Econometrica 79, p. 458, Definition 1.
The ranking can be given relative to any benchmark. The individual
losses need not have finite means if their differences are integrable.
-/

@[expose] public section
namespace Econometrics.Estimation
open MeasureTheory

variable {I R : Type*} [LinearOrder R]

/-- All minimizers, retaining ties (HLN, p. 458, Definition 1). -/
noncomputable def optimalSet (S : Finset I) (r : I → R) : Finset I := by
  classical
  exact S.filter fun i => ∀ j ∈ S, r i ≤ r j

theorem mem_optimalSet {S : Finset I} {r : I → R} {i : I} :
    i ∈ optimalSet S r ↔ i ∈ S ∧ ∀ j ∈ S, r i ≤ r j := by
  classical
  exact Finset.mem_filter

theorem optimalSet_nonempty {S : Finset I} (r : I → R) (h : S.Nonempty) :
    (optimalSet S r).Nonempty := by
  obtain ⟨i, hi, hr⟩ := S.exists_min_image r h
  exact ⟨i, mem_optimalSet.mpr ⟨hi, hr⟩⟩

/-- The best alternatives tie. On a superset containing them the
equal-performance null holds exactly at the target (HLN, p. 458, (1)). -/
theorem equal_iff_optimalSet {S T : Finset I} {r : I → R} (hne : S.Nonempty)
    (h : optimalSet S r ⊆ T) (ht : T ⊆ S) :
    (∀ i ∈ T, ∀ j ∈ T, r i = r j) ↔ T = optimalSet S r := by
  obtain ⟨k, hk⟩ := optimalSet_nonempty r hne
  constructor
  · intro he
    refine Finset.Subset.antisymm (fun i hi => mem_optimalSet.mpr ⟨ht hi, ?_⟩) h
    rw [he i hi k (h hk)]
    exact (mem_optimalSet.mp hk).2
  · rintro rfl i hi j hj
    obtain ⟨hi,ri⟩ := mem_optimalSet.mp hi
    obtain ⟨hj,rj⟩ := mem_optimalSet.mp hj
    exact le_antisymm (ri j hj) (rj i hi)

theorem optimalSet_singleton_iff {S : Finset I} {r : I → R} {i : I} :
    optimalSet S r = {i} ↔ i ∈ S ∧ ∀ j ∈ S, j ≠ i → r i < r j := by
  constructor
  · intro he
    obtain ⟨hi,hr⟩ := mem_optimalSet.mp (show i ∈ optimalSet S r by simp [he])
    refine ⟨hi, fun j hj hn => lt_of_not_ge fun hji => hn ?_⟩
    have hj' : j ∈ optimalSet S r := mem_optimalSet.mpr
      ⟨hj, fun k hk => hji.trans (hr k hk)⟩
    simpa [he] using hj'
  · rintro ⟨hi,hr⟩
    ext j
    rw [mem_optimalSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hj,h⟩
      exact by_contra fun hn => (hr j hj hn).not_ge (h i hi)
    rintro rfl
    refine ⟨hi, fun k hk => ?_⟩
    by_cases h : k = j
    · exact le_of_eq (congrArg r h.symm)
    exact (hr k hk h).le

/-- Relative risks suffice even with a common nonintegrable component.
Local identity for HLN, p. 458, Definition 1. -/
theorem optimalSet_relative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset I} (L : I → Ω → ℝ) (base : Ω → ℝ)
    (h : ∀ i ∈ S, Integrable (L i - base) μ) {i : I} :
    i ∈ optimalSet S (fun j => ∫ ω, L j ω - base ω ∂μ) ↔
      i ∈ S ∧ ∀ j ∈ S, (∫ ω, L i ω - L j ω ∂μ) ≤ 0 := by
  rw [mem_optimalSet]
  refine and_congr_right fun hi => forall_congr' fun j => forall_congr' fun hj => ?_
  have he : (fun ω => L i ω - L j ω) = fun ω => (L i - base) ω - (L j - base) ω := by
    funext ω
    simp
  rw [he, integral_sub (h i hi) (h j hj), sub_nonpos]
  rfl

end Econometrics.Estimation
