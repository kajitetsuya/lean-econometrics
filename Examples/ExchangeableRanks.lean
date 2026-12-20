module

import Econometrics.Statistics.Prediction.ExchangeableRanks
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-! # Four exchangeable scores -/

open MeasureTheory Econometrics.Statistics.Prediction
open scoped ENNReal

namespace Econometrics.Examples.ExchangeableRanks

private abbrev Perm := Equiv.Perm (Fin 4)
local instance : MeasurableSpace Perm := ⊤

private noncomputable def uniform : Measure Perm := Measure.uniformOfFinset Finset.univ

local instance : IsProbabilityMeasure uniform := by
  classical
  refine ⟨?_⟩
  rw [uniform, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp [Fintype.card_ne_zero]) (by simp)

private def scores (π : Perm) (i : Fin 4) : ℝ := (π i).val

private theorem uniform_reindexed : Exchangeable uniform scores := by
  classical
  intro σ
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs,
    uniform, Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  congr 2
  apply Finset.card_bij (fun π _ => σ.trans π)
  · intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  · intro π _ τ _ h
    apply Equiv.ext
    intro i
    have h' := congrArg (fun ρ : Perm => ρ (σ.symm i)) h
    simpa using h'
  · intro π hπ
    refine ⟨σ.symm.trans π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have heq : σ.trans (σ.symm.trans π) = π := by ext i; simp
      show scores (σ.trans (σ.symm.trans π)) ∈ s
      rw [heq]
      exact (Finset.mem_filter.mp hπ).2
    · ext i
      simp

/-- Randomly permuting scores 0, 1, 2 and 3 gives exact coverage 3/4 at rank three. -/
theorem distinct_coverage :
    uniform.real {π | lowerRank (scores π) (3 : Fin 4) < 3} = (3 / 4 : ℝ) := by
  have hd : ∀ᵐ π ∂uniform, Function.Injective (scores π) :=
    Filter.Eventually.of_forall fun π _ _ h =>
      π.injective (Fin.ext (Nat.cast_inj.mp h))
  simpa using exchangeable_rank_exact Measurable.of_discrete uniform_reindexed hd
    (3 : Fin 4) 3 (by simp)

/-- When all four scores are tied, the same rank cutoff accepts with probability one. -/
theorem tied_coverage :
    uniform.real {π | lowerRank (fun _ : Fin 4 => scores π 0) (3 : Fin 4) < 3} = 1 := by
  have h : {π | lowerRank (fun _ : Fin 4 => scores π 0) (3 : Fin 4) < 3} = Set.univ := by
    ext π
    simp [lowerRank]
  rw [h, probReal_univ]

end Econometrics.Examples.ExchangeableRanks

#print axioms Econometrics.Examples.ExchangeableRanks.distinct_coverage
