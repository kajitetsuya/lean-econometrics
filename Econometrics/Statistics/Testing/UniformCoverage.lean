module

public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Uniform lower coverage

Index by feasible pairs, for example `{x : P × ℝ // x.2 ∈ Set.Icc (L x.1) (U x.1)}`.
Each entry can use its own experiment. The coverage function takes probabilities as
inputs to the uniformity argument, so it does not impose a common sample space.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics

variable {ι : Type*} {p : ℕ → ι → ℝ} {q : ℝ}

/-- Every level strictly below the target is eventually met for every feasible index.
The statement is vacuous for an empty index type. -/
def UniformLowerCoverage (p : ℕ → ι → ℝ) (q : ℝ) : Prop :=
  ∀ b < q, ∀ᶠ n in atTop, ∀ i, b < p n i

/-- Checking arbitrary sequences of feasible indices suffices. Pointwise convergence
at each fixed index alone would not permit the choice of a new witness at each row. -/
theorem uniformLowerCoverage_iff_sequences :
    UniformLowerCoverage p q ↔
      ∀ i : ℕ → ι, ∀ b < q, ∀ᶠ n in atTop, b < p n (i n) := by
  classical
  constructor
  · intro h i b hb
    exact (h b hb).mono fun n hn => hn (i n)
  intro h b hb
  rcases isEmpty_or_nonempty ι with he | hi
  · exact Eventually.of_forall fun _ i => isEmptyElim i
  obtain ⟨i₀⟩ := hi
  have select (n : ℕ) : ∃ i, b < p n i → ∀ j, b < p n j := by
    by_cases hall : ∀ j, b < p n j
    · exact ⟨i₀, fun _ => hall⟩
    obtain ⟨j, hj⟩ := not_forall.mp hall
    exact ⟨j, fun hj' => (hj hj').elim⟩
  choose i hi using select
  exact (h i b hb).mono hi


private theorem inf_le_entry (hp : ∀ n i, 0 ≤ p n i) (n : ℕ) (i : ι) :
    (⨅ j, p n j) ≤ p n i :=
  ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hp n j⟩ i

private theorem UniformLowerCoverage.eventually_lt_inf [Nonempty ι]
    (h : UniformLowerCoverage p q) (b : ℝ) (hb : b < q) :
    ∀ᶠ n in atTop, b < ⨅ i, p n i := by
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  exact (h c hc').mono fun _ hn => hc.trans_le (le_ciInf fun i => (hn i).le)

/-- The usual infimal coverage criterion, only for nonempty classes. The infimum
need not be attained, and no measurable selector of least favorable laws is used. -/
theorem uniformLowerCoverage_iff_liminf [Nonempty ι]
    (hp : ∀ n i, 0 ≤ p n i) (hp' : ∀ n i, p n i ≤ 1) :
    UniformLowerCoverage p q ↔ q ≤ liminf (fun n => ⨅ i, p n i) atTop := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hu : ∀ᶠ n in atTop, (⨅ j, p n j) ≤ 1 :=
    Eventually.of_forall fun n => (inf_le_entry hp n i).trans (hp' n i)
  have hl : ∀ᶠ n in atTop, 0 ≤ ⨅ j, p n j :=
    Eventually.of_forall fun n => le_ciInf (hp n)
  rw [le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge hl)]
  exact ⟨fun h => h.eventually_lt_inf, fun h b hb =>
    (h b hb).mono fun n hn j => hn.trans_le (inf_le_entry hp n j)⟩

/-- A least favorable sequence turns the lower bound into exact limiting infimal coverage. -/
theorem UniformLowerCoverage.tendsto_inf (h : UniformLowerCoverage p q)
    (hp : ∀ n i, 0 ≤ p n i) (i : ℕ → ι)
    (hi : Tendsto (fun n => p n (i n)) atTop (𝓝 q)) :
    Tendsto (fun n => ⨅ j, p n j) atTop (𝓝 q) := by
  let : Nonempty ι := ⟨i 0⟩
  exact tendsto_order.mpr ⟨h.eventually_lt_inf, fun b hb =>
    (hi.eventually (gt_mem_nhds hb)).mono fun n hn =>
      (inf_le_entry hp n (i n)).trans_lt hn⟩

/-- Lower coverage for moving events. Open inner regions increase to a region of
sufficient limiting probability. Each fixed inner region must eventually imply
acceptance outside an exceptional event whose probability tends to zero.
No density, nonsingularity or null boundary assumption is needed. -/
theorem eventually_lt_measureReal_of_open_exhaustion
    {κ E : Type*} {l : Filter κ} {Ω : κ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {μ : (n : κ) → Measure (Ω n)} {ν : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {X : (n : κ) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z μ ν)
    {A B : (n : κ) → Set (Ω n)}
    (hB : Tendsto (fun n => (μ n).real (B n)) l (𝓝 0))
    (G : ℕ → Set E) (ho : ∀ k, IsOpen (G k)) (hm : Monotone G)
    (hsub : ∀ k, ∀ᶠ n in l, X n ⁻¹' G k ⊆ A n ∪ B n)
    {b : ℝ} (hb : b < (ν.map Z).real (⋃ k, G k)) :
    ∀ᶠ n in l, b < (μ n).real (A n) := by
  by_cases hn : b < 0
  · exact Eventually.of_forall fun _ => hn.trans_le measureReal_nonneg
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  have hc₀ := (le_of_not_gt hn).trans hbc.le
  have ht := tendsto_measure_iUnion_atTop (μ := ν.map Z) hm
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds
    ((ENNReal.ofReal_lt_iff_lt_toReal hc₀ (measure_ne_top _ _)).mpr hc))).exists
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto (ho k)
  have he := eventually_lt_of_lt_liminf (lt_of_lt_of_le hk hp)
  filter_upwards [he, hsub k, hB.eventually (gt_mem_nhds (sub_pos.mpr hbc))] with n hn hs hsmall
  change ENNReal.ofReal c < (μ n).map (X n) (G k) at hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (ho k).measurableSet] at hn
  have hlt : c < (μ n).real (X n ⁻¹' G k) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hc₀ (measure_ne_top _ _)).mp hn
  have hu := hlt.trans_le ((measureReal_mono hs).trans (measureReal_union_le _ _))
  exact (lt_sub_comm.mp hsmall).trans (sub_lt_iff_lt_add.mpr hu)

end Econometrics.Statistics
