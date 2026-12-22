module

public import Econometrics.Statistics.Sampling.TrainingCells
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-!
# Two complementary training folds and witness-based nuisance estimation
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open Econometrics.Statistics
open scoped Topology BigOperators ENNReal

namespace Econometrics.Estimation.CrossFitted

/-- The first half evaluates using the second half, and the second half evaluates
using the first. For odd sample sizes the extra row is in the second half. -/
def trainingIndex (n : ℕ) (evalFirst : Bool) (i : Fin (n / 2)) : ℕ :=
  if evalFirst then n / 2 + i else i

theorem trainingIndex_injective (n : ℕ) (fold : Bool) :
    Function.Injective (trainingIndex n fold) := by
  cases fold <;> intro i j h <;> simp [trainingIndex] at h <;> exact Fin.ext h

theorem trainingIndex_lt (n : ℕ) (fold : Bool) (i : Fin (n / 2)) :
    trainingIndex n fold i < n := by
  have bound : n / 2 + n / 2 ≤ n := by
    rw [← Nat.mul_two]
    exact Nat.div_mul_le_self n 2
  cases fold
  · exact lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right _ _) bound)
  · exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) bound

/-- Pick the held-out fold of an actual row. -/
def firstHalf (n k : ℕ) : Bool := decide (k < n / 2)

theorem trainingIndex_other_half (n k : ℕ) (i : Fin (n / 2)) :
    firstHalf n (trainingIndex n (firstHalf n k) i) = !(firstHalf n k) := by
  have hi := i.isLt
  by_cases hk : k < n / 2
  · have h : ¬ n / 2 + (i : ℕ) < n / 2 := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp [firstHalf, trainingIndex, hk, h]
  · simp [firstHalf, trainingIndex, hk, hi]

/-- Fit the outcome of a deterministic cell using any recorded training row in it.
If the cell is absent the routine uses a zero fallback. -/
noncomputable def cellFit {R : Type*} {n : ℕ} (rows : Fin n → R)
    (cell : Set R) (value : R → ℝ) : ℝ := by
  classical
  exact if h : ∃ i, rows i ∈ cell then value (rows (Classical.choose h)) else 0

theorem cellFit_eq_of_cell_constant {R : Type*} {n : ℕ} (rows : Fin n → R)
    (cell : Set R) (value : R → ℝ) (a : ℝ) (present : ∃ i, rows i ∈ cell)
    (constant : ∀ z ∈ cell, value z = a) : cellFit rows cell value = a := by
  classical
  unfold cellFit
  rw [dite_eq_left present]
  exact constant _ (Classical.choose_spec present)

/-- Midpoint of the observed extreme outcomes, with a zero fallback for empty training. -/
noncomputable def midrange {n : ℕ} (ys : Fin n → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset (Fin n)).Nonempty then
    (Finset.univ.inf' h ys + Finset.univ.sup' h ys) / 2 else 0

/-- When both support endpoints are represented, the midpoint learns their center. -/
theorem midrange_eq_of_endpoints {n : ℕ} (ys : Fin n → ℝ) (a b : ℝ)
    (bound : ∀ i, a ≤ ys i ∧ ys i ≤ b)
    (low : ∃ i, ys i = a) (high : ∃ j, ys j = b) :
    midrange ys = (a + b) / 2 := by
  classical
  obtain ⟨i, hi⟩ := low
  obtain ⟨j, hj⟩ := high
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ _⟩
  unfold midrange
  rw [dite_eq_left h]
  have hmin : Finset.univ.inf' h ys = a := le_antisymm
    (by rw [← hi]; exact Finset.inf'_le _ (Finset.mem_univ i))
    (Finset.le_inf' _ _ fun k _ => (bound k).1)
  have hmax : Finset.univ.sup' h ys = b := le_antisymm
    (Finset.sup'_le _ _ fun k _ => (bound k).2)
    (by rw [← hj]; exact Finset.le_sup' _ (Finset.mem_univ j))
  rw [hmin, hmax]

/-- The clipped empirical fraction of flagged outcomes among rows in a cell. -/
noncomputable def clippedFraction {R : Type*} {n : ℕ} (rows : Fin n → R)
    (cell : Set R) (flag : R → Bool) : ℝ := by
  classical
  let total := (Finset.univ.filter fun j => rows j ∈ cell).card
  let hits := (Finset.univ.filter fun j => rows j ∈ cell ∧ flag (rows j) = true).card
  exact max (1 / 4) (min (3 / 4) ((hits : ℝ) / total))

/-- Clipping keeps each fitted propensity positive, even in an empty training stratum. -/
theorem clippedFraction_bounds {R : Type*} {n : ℕ} (rows : Fin n → R)
    (cell : Set R) (flag : R → Bool) :
    (1 / 4 : ℝ) ≤ clippedFraction rows cell flag ∧ clippedFraction rows cell flag ≤ 3 / 4 := by
  classical
  unfold clippedFraction
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  {μ : Measure Ω} {P : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] in
/-- Both training folds contain every required positive-probability cell with
probability approaching one. The folds need no mutual independence in this bound. -/
theorem tendsto_absentInEitherFold (obs : ℕ → Ω → R)
    (hIndep : iIndepFun obs μ) (hM : ∀ i, Measurable (obs i)) (hL : ∀ i, HasLaw (obs i) P μ)
    {C : Type*} [Fintype C] (cell : C → Set R) (hCell : ∀ c, MeasurableSet (cell c))
    (hPos : ∀ c, 0 < P (cell c)) :
    Tendsto (fun n => μ {ω | ∃ b : Bool, ∃ c, ∀ j,
      obs (trainingIndex n b j) ω ∉ cell c}) atTop (𝓝 0) := by
  let B (n : ℕ) (bc : Bool × C) := {ω | ∀ j, obs (trainingIndex n bc.1 j) ω ∉ cell bc.2}
  have hConv (bc : Bool × C) : Tendsto (fun n => μ (B n bc)) atTop (𝓝 0) := by
    have he (n : ℕ) : μ (B n bc) = (P (cell bc.2)ᶜ) ^ (n / 2) :=
      measure_trainingCell_absent obs hIndep hM hL _ (trainingIndex_injective n bc.1) _ (hCell bc.2)
    simp_rw [he]
    have hlt : P (cell bc.2)ᶜ < 1 := by
      rw [measure_compl (hCell bc.2) (measure_ne_top _ _), measure_univ]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hPos bc.2).ne'
    have hHalf : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
      refine tendsto_atTop.mpr fun a => (eventually_ge_atTop (2 * a)).mono ?_
      intro n h
      omega
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).comp hHalf
  have hSum : Tendsto (fun n => ∑ bc : Bool × C, μ (B n bc)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun bc _ => hConv bc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
  intro n
  have hEq : {ω | ∃ b : Bool, ∃ c, ∀ j, obs (trainingIndex n b j) ω ∉ cell c} =
      ⋃ bc, B n bc := by ext ω; simp [B, Prod.exists]
  change μ {ω | ∃ b : Bool, ∃ c, ∀ j, obs (trainingIndex n b j) ω ∉ cell c} ≤
    ∑ bc, μ (B n bc)
  rw [hEq]
  simpa only [tsum_fintype] using measure_iUnion_le (B n)

end Econometrics.Estimation.CrossFitted
