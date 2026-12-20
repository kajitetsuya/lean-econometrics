module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-!
# Consistency of approximate extremum estimators

Separation of the population optimum converts criterion error into a bound on parameter
error. The convergence-in-measure arguments only need tail bounds. Separate
measurability checks apply when passing to laws. Finite parameter sets admit
a uniform bound whenever each criterion value converges in probability.
-/

@[expose] public section

namespace Econometrics.Estimation

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The population criterion is uniformly below its value at `θ₀` outside each ball. -/
def SeparatedMaximum {Θ : Type*} [PseudoMetricSpace Θ] (Q : Θ → ℝ) (θ₀ : Θ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ, ε ≤ dist θ θ₀ → δ ≤ Q θ₀ - Q θ

/-- The population loss is uniformly above its value at `θ₀` outside each ball. -/
def SeparatedMinimum {Θ : Type*} [PseudoMetricSpace Θ] (Q : Θ → ℝ) (θ₀ : Θ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ, ε ≤ dist θ θ₀ → δ ≤ Q θ - Q θ₀

/-- The population gap at an approximate sample maximizer is bounded by twice the
uniform criterion error plus the optimization error. -/
theorem population_gap_le_of_approximate_maximizer {Θ : Type*}
    {Q q : Θ → ℝ} {θ₀ fit : Θ} {u r : ℝ}
    (hUniform : ∀ θ, |q θ - Q θ| ≤ u)
    (hOpt : q θ₀ ≤ q fit + r) :
    Q θ₀ - Q fit ≤ 2 * u + r := by
  have hTarget := (abs_le.mp (hUniform θ₀)).1
  have hEstimate := (abs_le.mp (hUniform fit)).2
  linarith

/-- A gap at the fitted value controls the error. Both separation and the gap
bound need hold only on the good samples. The admissible sets may expand with n. -/
theorem tendstoInMeasure_of_local_gap
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] {μ : Measure Ω}
    {est : ℕ → Ω → Θ} {θ₀ : Θ} {U R : ℕ → Ω → ℝ}
    (gap : Θ → ℝ) (domain : ℕ → Set Θ) (bad : ℕ → Set Ω)
    (hSep : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ t ∈ domain n, ε ≤ dist t θ₀ → δ ≤ gap t)
    (hFit : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ω ∉ bad n →
      est n ω ∈ domain n ∧ gap (est n ω) ≤ 2 * U n ω + R n ω)
    (hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0))
    (hu : TendstoInMeasure μ U atTop (fun _ => 0))
    (hr : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ est atTop (fun _ => θ₀) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hGap⟩ := hSep ε hε
  have hU := tendstoInMeasure_iff_dist.mp hu (δ / 4) (by positivity)
  have hR := tendstoInMeasure_iff_dist.mp hr (δ / 4) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hBad.add (hU.add hR)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hGap, hFit] with n hgap hfit
  let B := {ω | δ / 4 ≤ dist (U n ω) 0}
  let C := {ω | δ / 4 ≤ dist (R n ω) 0}
  refine (measure_mono_ae (t := bad n ∪ (B ∪ C)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le B C)))
  filter_upwards [hfit] with ω hw hd
  by_cases hb : ω ∈ bad n
  · exact Or.inl hb
  obtain ⟨hs,hu'⟩ := hw hb
  refine Or.inr ?_
  change δ / 4 ≤ dist (U n ω) 0 ∨ δ / 4 ≤ dist (R n ω) 0
  by_contra! hsmall
  have hpop := hgap _ hs hd
  simp only [Real.dist_eq, sub_zero] at hsmall
  linarith [le_abs_self (U n ω), le_abs_self (R n ω)]

/-- Only the one-sided errors at the estimate and at the target are needed.
In particular there is no supremum or measurability assumption on a criterion class. -/
theorem tendstoInMeasure_of_local_maximizer
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    {μ : Measure Ω} {Q : Θ → ℝ} {Qn : ℕ → Ω → Θ → ℝ}
    {θ₀ : Θ} {est : ℕ → Ω → Θ} {U R : ℕ → Ω → ℝ}
    (hSep : SeparatedMaximum Q θ₀)
    (hLocal : ∀ n, ∀ᵐ ω ∂μ, Q θ₀ - Qn n ω θ₀ ≤ U n ω ∧
      Qn n ω (est n ω) - Q (est n ω) ≤ U n ω)
    (hOpt : ∀ n, ∀ᵐ ω ∂μ, Qn n ω θ₀ ≤ Qn n ω (est n ω) + R n ω)
    (hu : TendstoInMeasure μ U atTop (fun _ => 0))
    (hr : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ est atTop (fun _ => θ₀) := by
  refine tendstoInMeasure_of_local_gap (fun θ => Q θ₀ - Q θ)
    (fun _ => univ) (fun _ => ∅) ?_ ?_ (by simp) hu hr
  · intro ε hε
    obtain ⟨δ, hd, h⟩ := hSep ε hε
    exact ⟨δ, hd, .of_forall fun _ t _ ht => h t ht⟩
  · refine .of_forall fun n => ?_
    filter_upwards [hLocal n,hOpt n] with ω h ho _
    exact ⟨mem_univ _, by linarith [h.1, h.2]⟩

/-- An approximate maximizer converges in probability under population separation and
vanishing uniform and optimization errors. For each sample size the uniform bound
holds on a common full-measure set for all parameter values. -/
theorem tendstoInMeasure_of_approximate_maximizer
    {Ω Θ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ]
    {μ : Measure Ω} {Q : Θ → ℝ} {Qn : ℕ → Ω → Θ → ℝ}
    {θ₀ : Θ} {est : ℕ → Ω → Θ} {U R : ℕ → Ω → ℝ}
    (hSep : SeparatedMaximum Q θ₀)
    (hUniform : ∀ n, ∀ᵐ ω ∂μ, ∀ θ, |Qn n ω θ - Q θ| ≤ U n ω)
    (hOpt : ∀ n, ∀ᵐ ω ∂μ, Qn n ω θ₀ ≤ Qn n ω (est n ω) + R n ω)
    (hUniformLimit : TendstoInMeasure μ U atTop (fun _ => 0))
    (hOptLimit : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ est atTop (fun _ => θ₀) := by
  refine tendstoInMeasure_of_local_maximizer hSep ?_ hOpt hUniformLimit hOptLimit
  intro n
  filter_upwards [hUniform n] with ω h
  exact ⟨by linarith [(abs_le.mp (h θ₀)).1],
    (abs_le.mp (h (est n ω))).2⟩

/-- Minimization version of extremum consistency. -/
theorem tendstoInMeasure_of_approximate_minimizer
    {Ω Θ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ]
    {μ : Measure Ω} {Q : Θ → ℝ} {Qn : ℕ → Ω → Θ → ℝ}
    {θ₀ : Θ} {est : ℕ → Ω → Θ} {U R : ℕ → Ω → ℝ}
    (hSep : SeparatedMinimum Q θ₀)
    (hUniform : ∀ n, ∀ᵐ ω ∂μ, ∀ θ, |Qn n ω θ - Q θ| ≤ U n ω)
    (hOpt : ∀ n, ∀ᵐ ω ∂μ, Qn n ω (est n ω) ≤ Qn n ω θ₀ + R n ω)
    (hUniformLimit : TendstoInMeasure μ U atTop (fun _ => 0))
    (hOptLimit : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ est atTop (fun _ => θ₀) := by
  refine tendstoInMeasure_of_approximate_maximizer (Q := fun θ => -Q θ)
    (Qn := fun n ω θ => -Qn n ω θ) ?_ ?_ ?_ hUniformLimit hOptLimit
  · intro ε hε
    obtain ⟨δ, hδ, hGap⟩ := hSep ε hε
    exact ⟨δ, hδ, fun θ hθ => by linarith [hGap θ hθ]⟩
  · intro n
    filter_upwards [hUniform n] with ω h θ
    have hNeg : -Qn n ω θ - -Q θ = -(Qn n ω θ - Q θ) := by linarith
    rw [hNeg, abs_neg]
    exact h θ
  · intro n
    filter_upwards [hOpt n] with ω h
    linarith

/-- Sum of absolute criterion errors over a finite parameter set. -/
noncomputable def finiteCriterionError {Ω Θ : Type*} [Fintype Θ]
    (Q : Θ → ℝ) (Qn : ℕ → Ω → Θ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ θ, |Qn n ω θ - Q θ|

/-- The finite criterion bound dominates every individual error. -/
theorem abs_sub_le_finiteCriterionError {Ω Θ : Type*} [Fintype Θ]
    (Q : Θ → ℝ) (Qn : ℕ → Ω → Θ → ℝ) (n : ℕ) (ω : Ω) (θ : Θ) :
    |Qn n ω θ - Q θ| ≤ finiteCriterionError Q Qn n ω :=
  Finset.single_le_sum (f := fun t => |Qn n ω t - Q t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ θ)

/-- The finite criterion bound is measurable when every criterion value is measurable. -/
theorem measurable_finiteCriterionError {Ω Θ : Type*} [MeasurableSpace Ω] [Fintype Θ]
    {Q : Θ → ℝ} {Qn : ℕ → Ω → Θ → ℝ}
    (hQn : ∀ n θ, Measurable (fun ω => Qn n ω θ)) (n : ℕ) :
    Measurable (finiteCriterionError Q Qn n) := by
  unfold finiteCriterionError
  fun_prop

/-- Pointwise convergence in probability yields a vanishing uniform error on a finite
parameter set. The proof uses a finite union bound on criterion-error events. -/
theorem tendstoInMeasure_finiteCriterionError {Ω Θ : Type*} [MeasurableSpace Ω] [Fintype Θ]
    {μ : Measure Ω} {Q : Θ → ℝ} {Qn : ℕ → Ω → Θ → ℝ}
    (hPoint : ∀ θ, TendstoInMeasure μ (fun n ω => Qn n ω θ) atTop (fun _ => Q θ)) :
    TendstoInMeasure μ (finiteCriterionError Q Qn) atTop (fun _ => 0) := by
  classical
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  let cutoff : ℝ := ε / (Fintype.card Θ + 1)
  have hCutoff : 0 < cutoff := by dsimp [cutoff]; positivity
  let events (n : ℕ) (θ : Θ) := {ω | cutoff ≤ dist (Qn n ω θ) (Q θ)}
  have hTails (θ : Θ) : Tendsto (fun n => μ (events n θ)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (hPoint θ) cutoff hCutoff
  have hSum : Tendsto (fun n => ∑ θ, μ (events n θ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun θ _ => hTails θ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => bot_le) (fun n => ?_)
  refine (measure_mono (t := ⋃ θ ∈ Finset.univ, events n θ) ?_).trans
    (measure_biUnion_finset_le _ _)
  intro ω hω
  by_contra hNone
  have hAll (θ : Θ) : |Qn n ω θ - Q θ| ≤ cutoff := by
    apply le_of_lt
    by_contra! hθ
    exact hNone (by
      simp only [Set.mem_iUnion]
      exact ⟨θ, Finset.mem_univ θ, by simpa [events, Real.dist_eq] using hθ⟩)
  have hNonneg : 0 ≤ finiteCriterionError Q Qn n ω :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hBound : finiteCriterionError Q Qn n ω ≤ (Fintype.card Θ : ℝ) * cutoff := by
    simpa [finiteCriterionError] using Finset.sum_le_sum (s := Finset.univ) (fun θ _ => hAll θ)
  change ε ≤ dist (finiteCriterionError Q Qn n ω) 0 at hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg] at hω
  have hIdentity : cutoff * ((Fintype.card Θ : ℝ) + 1) = ε := by
    dsimp [cutoff]
    apply div_mul_cancel₀
    positivity
  nlinarith

end Econometrics.Estimation
