module

public import Econometrics.Statistics.Testing.Elimination
public import Econometrics.Statistics.Testing.Family
import Mathlib.Tactic.Linarith

/-! # Simultaneous protection of the optimal set
Hansen, Lunde and Nason (2011), Econometrica 79, pp. 459–461, Theorems 1–2.
The finite bound controls a common error event over possible states. Tests
and selectors on the same sample may be arbitrarily dependent.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace Econometrics.Statistics.MCS

variable {I : Type*} [DecidableEq I] {G M : Finset I}

/-- States before reaching the target, provided no optimum has been lost.
Local reduction for HLN, p. 459, Theorem 1. -/
def mixed (G M : Finset I) := M.powerset.filter fun S => G ⊂ S

section Finite
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (r : Ω → Finset I → Prop) (e : Ω → Finset I → I)
  (he : ∀ ω S, S.Nonempty → e ω S ∈ S)

private theorem union_bound (A B : Set Ω) (h : ∀ ω, ω ∈ A ∨ ω ∈ B) :
    1 ≤ μ.real A + μ.real B := by
  have hu : A ∪ B = univ := eq_univ_of_forall h
  simpa only [hu, probReal_univ] using (measureReal_union_le (μ := μ) A B)

/-- Sufficient finite-sample condition for HLN, Theorem 2, pp. 460–461.
One common envelope must protect against rejection with a harmful
deletion. Separate marginal bounds on each state do not suffice. -/
theorem protected_coverage (hg : G.Nonempty) (hm : G ⊆ M)
    {bad : Set Ω} {α : ℝ} (hb : μ.real bad ≤ α)
    (safe : ∀ ω ∉ bad, ∀ S, G ⊆ S → S ⊆ M → 1 < S.card → r ω S → e ω S ∉ G) :
    1 - α ≤ μ.real {ω | G ⊆ survivors (r ω) (e ω) (he ω) M} := by
  refine sub_le_iff_le_add.mpr (le_trans (union_bound μ _ bad ?_) (add_le_add le_rfl hb))
  intro ω
  by_cases h : ω ∈ bad
  · exact Or.inr h
  left
  change G ⊆ survivors (r ω) (e ω) (he ω) M
  induction M using Finset.strongInductionOn with
  | _ S ih =>
    rw [survivors_step]
    split
    · rename_i hs
      have h' := safe ω h S hm (Finset.Subset.refl _) hs.1 hs.2
      have hd := Finset.erase_ssubset (he ω S (hg.mono hm))
      exact ih _ hd (Finset.subset_erase.mpr ⟨hm,h'⟩)
        (fun z hz T ht ht' => safe z hz T ht (ht'.trans (Finset.erase_subset _ _)))
    · exact hm

/-- Finite control of both mistakes in Theorem 1. The budget at a
strict superset pays for failure to reject or for selecting an optimum.
The two conclusions share that budget. Local derivation, HLN p. 459. -/
theorem error_bounds (hg : G.Nonempty) (hm : G ⊆ M) :
    let B := ∑ S ∈ mixed G M, (μ.real {ω | ¬ r ω S} + μ.real {ω | e ω S ∈ G})
    let A := fun ω => survivors (r ω) (e ω) (he ω) M
    1 - μ.real {ω | r ω G} - B ≤ μ.real {ω | G ⊆ A ω} ∧
      μ.real {ω | ¬ A ω ⊆ G} ≤ B := by
  intro B A
  let E := fun S => {ω | ¬ r ω S} ∪ {ω | e ω S ∈ G}
  let D := ⋃ S ∈ mixed G M, E S
  have hd : μ.real D ≤ B := (measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun _ _ => measureReal_union_le _ _)
  have good (ω) (h : ω ∉ D) (S) (hs : G ⊂ S) (ht : S ⊆ M) : r ω S ∧ e ω S ∉ G := by
    have hh : ω ∉ E S := fun hw => h (mem_iUnion₂.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hs⟩,hw⟩)
    exact ⟨of_not_not fun hn => hh (Or.inl hn), fun he' => hh (Or.inr he')⟩
  constructor
  · have hu : 1 ≤ μ.real {ω | G ⊆ A ω} + μ.real ({ω | r ω G} ∪ D) := by
      apply union_bound
      intro ω
      by_cases hw : ω ∈ D
      · exact Or.inr (Or.inr hw)
      by_cases hr : r ω G
      · exact Or.inr (Or.inl hr)
      exact Or.inl (coverage _ _ (he ω) hg hm hr (fun S hs ht _ => (good ω hw S hs ht).2))
    linarith [measureReal_union_le (μ := μ) {ω | r ω G} D]
  · refine le_trans (measureReal_mono ?_ (measure_ne_top μ D)) hd
    intro ω h
    by_contra hw
    exact h (exclusion _ _ (he ω) hg hm (fun S hs ht => (good ω hw S hs ht).1)
      (fun S hs ht => (good ω hw S hs ht).2))

end Finite

/-- HLN Theorem 1 (p. 459). Only test the size condition at G, and
power and safe selection at strict supersets. Failure probabilities
allow outer measures, and the entire inferior set is excluded together. -/
theorem consistency {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (r : (n : ℕ) → Ω n → Finset I → Prop) (e : (n : ℕ) → Ω n → Finset I → I)
    (he : ∀ n ω S, S.Nonempty → e n ω S ∈ S) (hg : G.Nonempty) (hm : G ⊆ M)
    {α : ℝ} (size : ∀ b > α, ∀ᶠ n in atTop, (μ n).real {ω | r n ω G} < b)
    (power : ∀ S ∈ mixed G M, Tendsto (fun n => (μ n).real {ω | ¬ r n ω S}) atTop (𝓝 0))
    (safe : ∀ S ∈ mixed G M, Tendsto (fun n => (μ n).real {ω | e n ω S ∈ G}) atTop (𝓝 0)) :
    let A := fun n ω => survivors (r n ω) (e n ω) (he n ω) M
    1 - α ≤ liminf (fun n => (μ n).real {ω | G ⊆ A n ω}) atTop ∧
      Tendsto (fun n => (μ n).real {ω | ¬ A n ω ⊆ G}) atTop (𝓝 0) := by
  intro A
  let B := fun n => ∑ S ∈ mixed G M,
    ((μ n).real {ω | ¬ r n ω S} + (μ n).real {ω | e n ω S ∈ G})
  have ht : Tendsto B atTop (𝓝 0) := by
    simpa [B] using tendsto_finsetSum (mixed G M) (fun S h => (power S h).add (safe S h))
  have h n := error_bounds (μ n) (r n) (e n) (he n) hg hm
  constructor
  · let f := fun n => (μ n).real {ω | G ⊆ A n ω}
    have hu : ∀ᶠ n in atTop, f n ≤ 1 := Eventually.of_forall fun n => by
      unfold f
      exact (measureReal_mono (subset_univ _)).trans (le_of_eq probReal_univ)
    have hl : ∀ᶠ n in atTop, 0 ≤ f n := Eventually.of_forall fun _ => measureReal_nonneg
    refine (le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge hl)).mpr ?_
    intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between (show α < 1-b by linarith)
    filter_upwards [size c hc, ht.eventually (gt_mem_nhds (show 0 < 1-b-c by linarith))]
      with n hn hn'
    exact lt_of_lt_of_le (show b < 1 - (μ n).real {ω | r n ω G} - B n by linarith) (h n).1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => measureReal_nonneg) (fun n => (h n).2)

/-- HLN, p. 460, Corollary 1. Nonemptiness upgrades exclusion to
exact selection for a unique optimum. -/
theorem singleton_selection {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A : (n : ℕ) → Ω n → Finset I) (i : I)
    (hn : ∀ n ω, (A n ω).Nonempty)
    (hx : Tendsto (fun n => (μ n).real {ω | ¬ A n ω ⊆ {i}}) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {ω | A n ω = {i}}) atTop (𝓝 1) := by
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.sub hx
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    apply sub_le_iff_le_add.mpr
    refine union_bound _ _ _ ?_
    intro ω
    by_cases h : A n ω ⊆ {i}
    · left
      obtain ⟨j,hj⟩ := hn n ω
      have hji := Finset.mem_singleton.mp (h hj)
      subst j
      exact Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hj)
    exact Or.inr h
  · intro n
    exact (measureReal_mono (subset_univ _)).trans (le_of_eq probReal_univ)

end Econometrics.Statistics.MCS
