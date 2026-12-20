module

public import Econometrics.Estimation.Extremum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Approximate extremum estimation on a two-point grid

The sample moment is the candidate parameter minus a measurable signal that converges
pointwise to zero. The estimator selects one at signal values at least one. Exact loss
minimization would switch at one half, so the estimator uses a stochastic error allowance.
The same sample criterion also illustrates normalized Gaussian location quasi-likelihood.
-/

@[expose] public section

namespace Econometrics.Estimation.Examples

open Filter MeasureTheory
open scoped Topology

abbrev ExtremumGrid := {θ : ℝ // θ ∈ ({0, 1} : Set ℝ)}

noncomputable instance : Fintype ExtremumGrid :=
  (Set.Finite.insert 0 (Set.finite_singleton (1 : ℝ))).fintype

def gridZero : ExtremumGrid := ⟨0, by simp⟩
def gridOne : ExtremumGrid := ⟨1, by simp⟩

private theorem grid_cases (θ : ExtremumGrid) : θ = gridZero ∨ θ = gridOne := by
  rcases θ with ⟨x, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  exact hx.imp Subtype.ext Subtype.ext

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A measurable approximate optimizer with an intentionally delayed switching threshold. -/
noncomputable def gridFit (signal : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ExtremumGrid :=
  if 1 ≤ signal n ω then gridOne else gridZero

/-- Squared sample moment with weight one. -/
noncomputable def gridCriterion (signal : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (θ : ExtremumGrid) : ℝ :=
  ((θ : ℝ) - signal n ω) ^ 2

/-- Stochastic tolerance for the delayed switching rule. -/
noncomputable def gridTolerance (signal : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * |signal n ω|

theorem gridFit_measurable {signal : ℕ → Ω → ℝ}
    (hSignal : ∀ n, Measurable (signal n)) (n : ℕ) :
    Measurable (gridFit signal n) := by
  classical
  exact Measurable.ite (measurableSet_le measurable_const (hSignal n))
    measurable_const measurable_const

omit [MeasurableSpace Ω] in
theorem gridFit_approximate (signal : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (θ : ExtremumGrid) :
    gridCriterion signal n ω (gridFit signal n ω) ≤
      gridCriterion signal n ω θ + gridTolerance signal n ω := by
  have hNonneg : 0 ≤ gridTolerance signal n ω := by unfold gridTolerance; positivity
  rcases grid_cases θ with rfl | rfl
  · by_cases hSwitch : 1 ≤ signal n ω
    · simp only [gridFit, ite_eq_left hSwitch, gridCriterion, gridZero, gridOne, gridTolerance]
      nlinarith [abs_nonneg (signal n ω)]
    · simpa [gridFit, hSwitch] using hNonneg
  · by_cases hSwitch : 1 ≤ signal n ω
    · simpa [gridFit, hSwitch] using hNonneg
    · simp only [gridFit, ite_eq_right hSwitch, gridCriterion, gridZero, gridOne, gridTolerance]
      nlinarith [le_abs_self (signal n ω)]

omit [MeasurableSpace Ω] in
/-- Whenever the signal lies strictly between one half and one, the optimizer chooses
zero even though one has strictly lower sample loss. -/
theorem gridFit_not_exact (signal : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hLo : 1 / 2 < signal n ω) (hHi : signal n ω < 1) :
    gridCriterion signal n ω gridOne < gridCriterion signal n ω (gridFit signal n ω) := by
  simp only [gridFit, ite_eq_right (not_le.mpr hHi), gridCriterion, gridZero, gridOne]
  nlinarith

private theorem gridSeparated :
    SeparatedMinimum (fun θ : ExtremumGrid => (θ : ℝ) ^ 2) gridZero := by
  intro ε hε
  refine ⟨1, by norm_num, fun θ hθ => ?_⟩
  rcases grid_cases θ with rfl | rfl
  · simp only [dist_self] at hθ
    exact False.elim (not_le.mpr hε hθ)
  · norm_num [gridOne, gridZero]

private theorem gridPointwise {signal : ℕ → Ω → ℝ}
    (hSignal : ∀ n, Measurable (signal n))
    (hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => signal n ω) atTop (𝓝 0)) (θ : ExtremumGrid) :
    TendstoInMeasure μ (fun n ω => gridCriterion signal n ω θ) atTop
      (fun _ => (θ : ℝ) ^ 2) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold gridCriterion
    fun_prop
  · filter_upwards [hLimit] with ω hω
    simpa [gridCriterion] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (θ : ℝ)) atTop (𝓝 (θ : ℝ))).sub hω).pow 2

private theorem gridToleranceLimit {signal : ℕ → Ω → ℝ}
    (hSignal : ∀ n, Measurable (signal n))
    (hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => signal n ω) atTop (𝓝 0)) :
    TendstoInMeasure μ (gridTolerance signal) atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold gridTolerance
    fun_prop
  · filter_upwards [hLimit] with ω hω
    simpa [gridTolerance, Real.norm_eq_abs] using hω.norm.const_mul (2 : ℝ)

/-- A sample criterion with explicit pointwise convergence and a stochastic error. -/
noncomputable def shrinkingSignal (shock : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / ((n : ℝ) + 1)) * shock ω

private theorem shrinkingSignal_measurable {shock : Ω → ℝ} (hShock : Measurable shock) (n : ℕ) :
    Measurable (shrinkingSignal shock n) :=
  measurable_const.mul hShock

omit [MeasurableSpace Ω] in
private theorem shrinkingSignal_limit (shock : Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => shrinkingSignal shock n ω) atTop (𝓝 0) := by
  simpa [shrinkingSignal] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (shock ω)

omit [MeasurableSpace Ω] in
/-- The optimization allowance is nonzero on every nonzero shock, at every sample size. -/
theorem shrinkingSignal_tolerance_pos (shock : Ω → ℝ) (n : ℕ) (ω : Ω)
    (hω : shock ω ≠ 0) : 0 < gridTolerance (shrinkingSignal shock) n ω := by
  unfold gridTolerance shrinkingSignal
  have hScale : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  exact mul_pos (by norm_num) (abs_pos.mpr (mul_ne_zero hScale.ne' hω))

/-- Consistency of the finite-grid approximate minimum-distance fit. The finite uniform
bound is derived from pointwise convergence of each squared sample moment. -/
theorem gridFit_consistent {signal : ℕ → Ω → ℝ}
    (hSignal : ∀ n, Measurable (signal n))
    (hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => signal n ω) atTop (𝓝 0)) :
    TendstoInMeasure μ (gridFit signal) atTop (fun _ => gridZero) := by
  refine tendstoInMeasure_of_approximate_minimizer (Qn := gridCriterion signal)
    (U := finiteCriterionError _ (gridCriterion signal)) (R := gridTolerance signal)
    gridSeparated
    (fun n => ae_of_all _ fun ω θ =>
      abs_sub_le_finiteCriterionError (fun t : ExtremumGrid => (t : ℝ) ^ 2)
        (gridCriterion signal) n ω θ)
    (fun n => ae_of_all _ fun ω => gridFit_approximate signal n ω gridZero)
    (tendstoInMeasure_finiteCriterionError (gridPointwise hSignal hLimit))
    (gridToleranceLimit hSignal hLimit)

/-- The squared-moment client with explicit pointwise convergence. -/
theorem shrinkingSignal_gridFit_consistent {shock : Ω → ℝ} (hShock : Measurable shock) :
    TendstoInMeasure μ (gridFit (shrinkingSignal shock)) atTop (fun _ => gridZero) :=
  gridFit_consistent (shrinkingSignal_measurable hShock)
    (ae_of_all _ (shrinkingSignal_limit shock))

/-- Negative squared loss is the Gaussian unit-variance location log-likelihood criterion
after dropping terms independent of the candidate and multiplying by two. Zero is its
pseudo-true location on this grid whenever the limiting sample mean is zero. -/
theorem gridQuasiLikelihood_consistent {shock : Ω → ℝ} (hShock : Measurable shock) :
    TendstoInMeasure μ (gridFit (shrinkingSignal shock)) atTop (fun _ => gridZero) := by
  let signal := shrinkingSignal shock
  let Q (θ : ExtremumGrid) : ℝ := (θ : ℝ) ^ 2
  have hSignal := shrinkingSignal_measurable hShock
  have hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => signal n ω) atTop (𝓝 0) :=
    ae_of_all _ (shrinkingSignal_limit shock)
  refine tendstoInMeasure_of_approximate_maximizer (Q := fun θ => -Q θ)
    (Qn := fun n ω θ => -gridCriterion signal n ω θ)
    (U := finiteCriterionError Q (gridCriterion signal)) (R := gridTolerance signal)
    ?_ ?_ ?_
    (tendstoInMeasure_finiteCriterionError (gridPointwise hSignal hLimit))
    (gridToleranceLimit hSignal hLimit)
  · intro ε hε
    obtain ⟨δ, hδ, hGap⟩ := gridSeparated ε hε
    exact ⟨δ, hδ, fun θ hθ => by change δ ≤ -Q gridZero - -Q θ; linarith [hGap θ hθ]⟩
  · intro n
    apply ae_of_all
    intro ω θ
    have hNeg : -gridCriterion signal n ω θ - -Q θ = -(gridCriterion signal n ω θ - Q θ) := by
      linarith
    rw [hNeg, abs_neg]
    exact abs_sub_le_finiteCriterionError Q _ n ω θ
  · intro n
    apply ae_of_all
    intro ω
    linarith [gridFit_approximate signal n ω gridZero]

end Econometrics.Estimation.Examples
