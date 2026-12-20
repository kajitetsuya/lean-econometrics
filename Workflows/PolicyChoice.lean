import Econometrics.Estimation.OptimalSet
import Econometrics.Statistics.Testing.EliminationCoverage
import Mathlib.Tactic

/-! Welfare maximization with simultaneous error bands.
Local application of Hansen, Lunde and Nason (2011), Definition 2
and a sufficient joint condition for Theorem 2, pp. 459–461.
-/

open MeasureTheory Econometrics.Estimation Econometrics.Statistics.MCS

namespace Walkthrough.PolicyChoice
variable {I Ω : Type*} [DecidableEq I] [Nonempty I] [MeasurableSpace Ω]

/-- Pick a minimum estimated welfare policy, breaking ties once. -/
noncomputable def worst (u : I → ℝ) (S : Finset I) : I :=
  if h : S.Nonempty then (S.exists_min_image u h).choose else Classical.arbitrary I

omit [DecidableEq I] in
theorem worst_mem (u : I → ℝ) (S : Finset I) (h : S.Nonempty) : worst u S ∈ S := by
  rw [worst, dite_eq_left h]
  exact (S.exists_min_image u h).choose_spec.1

def spread (u : I → ℝ) (d : ℝ) (S : Finset I) :=
  ∃ i ∈ S, ∃ j ∈ S, 2*d < u i - u j

/-- The same simultaneous band protects all adaptive stages.
The values may be dependent and the band width data-dependent. -/
theorem welfare_coverage (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Finset I) (hne : M.Nonempty) (w : I → ℝ) (u : Ω → I → ℝ)
    (d : Ω → ℝ) (α : ℝ)
    (h : μ.real {ω | ∃ i ∈ M, d ω < |u ω i - w i|} ≤ α) :
    1 - α ≤ μ.real {ω | optimalSet M (fun i => -w i) ⊆
      survivors (spread (u ω) (d ω)) (worst (u ω)) (worst_mem (u ω)) M} := by
  refine protected_coverage μ (fun ω => spread (u ω) (d ω)) (fun ω => worst (u ω))
    (fun ω => worst_mem (u ω)) (optimalSet_nonempty _ hne)
    (fun _ hi => (mem_optimalSet.mp hi).1) h ?_
  intro ω hw S _ hs _ hr hg
  obtain ⟨i,hi,j,hj,hij⟩ := hr
  have hb (k) (hk : k ∈ M) : |u ω k - w k| ≤ d ω :=
    le_of_not_gt fun ht => hw ⟨k,hk,ht⟩
  have hn : S.Nonempty := ⟨i,hi⟩
  have hworst : u ω (worst (u ω) S) ≤ u ω j := by
    rw [worst, dite_eq_left hn]
    exact (S.exists_min_image (u ω) hn).choose_spec.2 j hj
  have hbest := neg_le_neg_iff.mp ((mem_optimalSet.mp hg).2 i (hs hi))
  linarith [(abs_le.mp (hb i (hs hi))).2,
    (abs_le.mp (hb _ (hs (worst_mem (u ω) S hn)))).1]

end Walkthrough.PolicyChoice
