module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exchangeable ranks with conservative ties -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Econometrics.Statistics.Prediction

variable {ι Ω S : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace S]

/-- Reindex a finite vector, using the same convention for observations and scores. -/
def reindex (σ : Equiv.Perm ι) (x : ι → S) : ι → S := fun i => x (σ i)

omit [Fintype ι] in
theorem measurable_reindex (σ : Equiv.Perm ι) :
    Measurable (reindex (S := S) σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

/-- Invariance of the joint law under every permutation. -/
def Exchangeable (μ : Measure Ω) (X : Ω → ι → S) : Prop :=
  ∀ σ : Equiv.Perm ι, μ.map (reindex σ ∘ X) = μ.map X

/-- The zero-based lower rank counts only strictly smaller scores. -/
noncomputable def lowerRank (x : ι → ℝ) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => x j < x i).card

theorem lowerRank_reindex (σ : Equiv.Perm ι) (x : ι → ℝ) (i : ι) :
    lowerRank (reindex σ x) i = lowerRank x (σ i) := by
  classical
  simp only [lowerRank]
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro a _ b _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
    simpa [reindex] using (Finset.mem_filter.mp hj).2

theorem measurable_lowerRank (i : ι) : Measurable (fun x : ι → ℝ => lowerRank x i) := by
  classical
  have h : (fun x : ι → ℝ => lowerRank x i) =
      fun x => ∑ j : ι, if x j < x i then (1 : ℕ) else 0 := by
    ext x
    simp [lowerRank]
  rw [h]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const

/-- At least the first `k` indices are accepted, and a group of ties is accepted together. -/
theorem card_accepted_ge (x : ι → ℝ) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    k ≤ (Finset.univ.filter fun i => lowerRank x i < k).card := by
  classical
  let bad : Finset ι := Finset.univ.filter fun i => ¬lowerRank x i < k
  by_cases hb : bad.Nonempty
  · obtain ⟨i, hi, hmin⟩ := bad.exists_min_image x hb
    have hki : k ≤ lowerRank x i := Nat.le_of_not_gt ((Finset.mem_filter.mp hi).2)
    refine hki.trans (Finset.card_le_card fun j hj => ?_)
    have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hjbad
    exact (not_lt_of_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjbad⟩))) hj'
  · have hall (i : ι) : lowerRank x i < k := by
      by_contra hi
      exact hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simpa [hall] using hk

theorem lowerRank_lt_card (x : ι → ℝ) (i : ι) : lowerRank x i < Fintype.card ι := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => by
    have hi := Finset.mem_univ i
    rw [← h] at hi
    exact (lt_irrefl _) (Finset.mem_filter.mp hi).2⟩

/-- With distinct scores, the rank cutoff accepts exactly `k` indices. -/
theorem card_accepted_eq (x : ι → ℝ) (hx : Function.Injective x) (k : ℕ)
    (hk : k ≤ Fintype.card ι) :
    (Finset.univ.filter fun i => lowerRank x i < k).card = k := by
  classical
  let good : Finset ι := Finset.univ.filter fun i => lowerRank x i < k
  refine le_antisymm ?_ (card_accepted_ge x k hk)
  by_cases hg : good.Nonempty
  · obtain ⟨i, hi, hmax⟩ := good.exists_max_image x hg
    have hi' : lowerRank x i < k := (Finset.mem_filter.mp hi).2
    have hsub : good ⊆ insert i (Finset.univ.filter fun j => x j < x i) := by
      intro j hj
      rcases (hmax j hj).lt_or_eq with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_insert.mpr (Or.inl (hx h))
    exact (Finset.card_le_card hsub).trans <|
      (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt hi')
  · have h0 : good = ∅ := Finset.not_nonempty_iff_eq_empty.mp hg
    change good.card ≤ k
    simp [h0]

private theorem exchangeable_rank_integral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : Measurable X) (hEx : Exchangeable μ X)
    (i : ι) (k : ℕ) :
    Integrable (fun ω => ((Finset.univ.filter fun i => lowerRank (X ω) i < k).card : ℝ)) μ ∧
    (∫ ω, ((Finset.univ.filter fun i => lowerRank (X ω) i < k).card : ℝ) ∂μ) =
      Fintype.card ι * μ.real {ω | lowerRank (X ω) i < k} := by
  classical
  let A (j : ι) : Set (ι → ℝ) := {x | lowerRank x j < k}
  let B (j : ι) : Set Ω := X ⁻¹' A j
  have hA (j : ι) : MeasurableSet (A j) :=
    measurableSet_lt (measurable_lowerRank j) measurable_const
  have hB (j : ι) : MeasurableSet (B j) := hX (hA j)
  have heq (j : ι) : μ.real (B j) = μ.real (B i) := by
    let σ := Equiv.swap i j
    have h := congrArg (fun ν : Measure (ι → ℝ) => ν (A i)) (hEx σ)
    rw [Measure.map_apply ((measurable_reindex σ).comp hX) (hA i),
      Measure.map_apply hX (hA i)] at h
    have hset : (reindex σ ∘ X) ⁻¹' A i = B j := by
      ext ω
      change lowerRank (reindex σ (X ω)) i < k ↔ lowerRank (X ω) j < k
      rw [lowerRank_reindex]
      simp [σ]
    rw [hset] at h
    exact congrArg ENNReal.toReal h
  let I (j : ι) : Ω → ℝ := (B j).indicator fun _ => 1
  have hI (j : ι) : Integrable (I j) μ := (integrable_const _).indicator (hB j)
  have hpoint : (fun ω => ((Finset.univ.filter fun i => lowerRank (X ω) i < k).card : ℝ)) =
      fun ω => ∑ j, I j ω := by
    ext ω
    simp only [I, B, A, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Finset.sum_boole]
  rw [hpoint]
  refine ⟨integrable_finsetSum _ fun j _ => hI j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hI j]
  have hIntegral (j : ι) : (∫ ω, I j ω ∂μ) = μ.real (B i) := by
    change (∫ ω, (B j).indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real (B i)
    rw [integral_indicator (hB j), setIntegral_const, smul_eq_mul, mul_one, heq]
  simp only [hIntegral, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

/-- Each coordinate of a jointly exchangeable vector has the same conservative rank
coverage, at least the requested fraction of the vector length. -/
theorem exchangeable_rank_coverage {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : Measurable X) (hEx : Exchangeable μ X)
    (i : ι) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (k : ℝ) / Fintype.card ι ≤ μ.real {ω | lowerRank (X ω) i < k} := by
  classical
  obtain ⟨hI, hInt⟩ := exchangeable_rank_integral hX hEx i k
  have h := integral_mono (integrable_const (k : ℝ)) hI
    (fun ω => Nat.cast_le.mpr (card_accepted_ge (X ω) k hk))
  rw [hInt] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hcard : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  exact (div_le_iff₀ hcard).2 (by simpa only [mul_comm] using h)

theorem exchangeable_rank_exact {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : Measurable X) (hEx : Exchangeable μ X)
    (hDistinct : ∀ᵐ ω ∂μ, Function.Injective (X ω))
    (i : ι) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    μ.real {ω | lowerRank (X ω) i < k} = (k : ℝ) / Fintype.card ι := by
  classical
  have h := (exchangeable_rank_integral hX hEx i k).2
  have heq := integral_congr_ae (hDistinct.mono fun ω hω =>
    congrArg (fun j : ℕ => (j : ℝ)) (card_accepted_eq (X ω) hω k hk))
  rw [heq, integral_const, probReal_univ, one_smul] at h
  have hcard : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  exact (eq_div_iff hcard.ne').2 (by simpa only [mul_comm] using h.symm)

end Econometrics.Statistics.Prediction
