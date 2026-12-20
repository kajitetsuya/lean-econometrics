module

public import Econometrics.Statistics.Testing.Inversion
public import Econometrics.Statistics.Testing.UniformCoverage
import Mathlib.Tactic.Linarith

/-! # Finite families of tests and projection

No independence between
tests is used. Each upper bound applies to the probability of at least one
false rejection, including ties at a cutoff.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Econometrics.Statistics

variable {Ω I Θ Λ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Weighted Bonferroni inequality with a specified set of true nulls.
The allocation is deterministic and the p-value bound marginal.
-/
theorem fwer_le_of_superuniform [IsProbabilityMeasure μ] (trueNulls : Finset I) (p : I → Ω → ℝ)
    (weight : I → ℝ) {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hw : ∀ i ∈ trueNulls, 0 ≤ weight i)
    (hs : ∑ i ∈ trueNulls, weight i ≤ 1)
    (hp : ∀ i ∈ trueNulls, ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | p i ω ≤ t} ≤ t) :
    μ.real {ω | ∃ i ∈ trueNulls, p i ω ≤ α * weight i} ≤ α := by
  have he : {ω | ∃ i ∈ trueNulls, p i ω ≤ α * weight i} =
      ⋃ i ∈ trueNulls, {ω | p i ω ≤ α * weight i} := by ext; simp
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ trueNulls, α * weight i := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 := (Finset.single_le_sum hw hi).trans hs
      exact hp i hi _ ⟨mul_nonneg ha (hw i hi),
        (mul_le_mul_of_nonneg_left h1 ha).trans (by simpa using ha')⟩
    _ ≤ α := by rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left hs ha

/-- A rejected projected value requires rejection of each of its witnesses.
The null bound only needs to hold at one true witness. No measurability
of the image set in the target space is assumed. Local derivation. -/
theorem projected_coverage_of_size [IsProbabilityMeasure μ] (target : Θ → Λ) (reject : Θ → Set Ω)
    {θ : Θ} (hm : MeasurableSet (reject θ)) {α : ℝ} (hs : μ.real (reject θ) ≤ α) :
    1 - α ≤ μ.real {ω | target θ ∈ target '' invertTests reject ω} := by
  refine (coverage_invertTests_of_size μ hm hs).trans (measureReal_mono ?_)
  exact fun _ h => ⟨θ,h,rfl⟩

/-- Uniform lower coverage from an approximate size bound uniform over
feasible indices. Sample spaces, laws, candidates and projections can all
vary by row. The probability is an outer measure if the projected event is
not measurable. -/
theorem uniform_projected_coverage {P : Type*} {X : ℕ → P → Type*}
    [∀ n i, MeasurableSpace (X n i)]
    (law : (n : ℕ) → (i : P) → Measure (X n i)) [∀ n i, IsProbabilityMeasure (law n i)]
    (target : ℕ → P → Θ → Λ) (θ : ℕ → P → Θ)
    (reject : (n : ℕ) → (i : P) → Θ → Set (X n i))
    (hm : ∀ n i, MeasurableSet (reject n i (θ n i)))
    {α : ℝ} {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ i, (law n i).real (reject n i (θ n i)) ≤ α + δ n) :
    UniformLowerCoverage (fun n i => (law n i).real
      {ω | target n i (θ n i) ∈ target n i '' invertTests (reject n i) ω}) (1-α) := by
  intro b hb
  filter_upwards [h, hd.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hd'
  intro i
  exact lt_of_lt_of_le (by linarith : b < 1-(α+δ n))
    (projected_coverage_of_size (target n i) (reject n i) (hm n i) (hn i))

end Econometrics.Statistics
