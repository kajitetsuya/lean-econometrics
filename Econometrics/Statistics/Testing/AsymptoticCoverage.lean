module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Coverage from a distributional limit

A measurable acceptance set whose boundary has zero limiting mass has convergent coverage.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Econometrics.Statistics

/-- Coverage of a measurable continuity set along a family of experiments.
The statistic may be vector-valued, and each index has its own probability law. -/
theorem tendsto_measureReal_acceptance
    {ι E : Type*} {l : Filter ι} {Ω : ι → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {μ : (n : ι) → Measure (Ω n)} {ν : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {X : (n : ι) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z μ ν)
    {s : Set E} (hs : MeasurableSet s) (hboundary : (ν.map Z) (frontier s) = 0) :
    Tendsto (fun n => (μ n).real {ω | X n ω ∈ s}) l
      (𝓝 (ν.real {ω | Z ω ∈ s})) := by
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hboundary
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (ν.map Z) s)).comp hp
  change Tendsto (fun n => (((μ n).map (X n)) s).toReal) l
    (𝓝 (((ν.map Z) s).toReal)) at hr
  simp only [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hs,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hs] at hr
  exact hr

/-- A standard normal limit gives limiting coverage equal to its closed-interval mass. -/
theorem tendsto_measureReal_gaussian_interval
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | X n ω ∈ Set.Icc (-c) c}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  have hb : (ν.map Z) (frontier (Set.Icc (-c) c)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by simp)
    rw [hZ.map_eq, frontier_Icc (neg_le_self hc)]
    exact ((Set.finite_singleton c).insert (-c)).measure_zero _
  have ht := tendsto_measureReal_acceptance h measurableSet_Icc hb
  have he : ν.real {ω | Z ω ∈ Set.Icc (-c) c} =
      (gaussianReal 0 1).real (Set.Icc (-c) c) := by
    unfold Measure.real
    have hevent := Measure.map_apply_of_aemeasurable h.aemeasurable_limit
      (measurableSet_Icc : MeasurableSet (Set.Icc (-c) c))
    have heq : Z ⁻¹' Set.Icc (-c) c = {ω | Z ω ∈ Set.Icc (-c) c} := by ext ω; rfl
    rw [heq] at hevent
    rw [← hevent, hZ.map_eq]
  rwa [he] at ht

/-- A consistent reciprocal standard error studentizes a scalar Gaussian limit. -/
theorem tendstoInDistribution_studentized
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X se : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (h : TendstoInDistribution X atTop (fun ω => σ * Z ω) (fun _ => μ) ν)
    (hse : TendstoInMeasure μ (fun n ω => (se n ω)⁻¹) atTop (fun _ => σ⁻¹))
    (hm : ∀ n, AEMeasurable (fun ω => (se n ω)⁻¹) μ) :
    TendstoInDistribution (fun n ω => X n ω / se n ω) atTop Z (fun _ => μ) ν := by
  have ht := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hse hm
  simpa only [← div_eq_mul_inv, mul_div_cancel_left₀ _ hσ] using ht

/-- Studentized contrast acceptance gives limiting coverage at a normal cutoff. -/
theorem studentized_contrast_coverage
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (estimate se : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (θ : ℝ)
    {Z : Ω' → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (h : TendstoInDistribution (fun n ω => scale n * (estimate n ω - θ)) atTop
      (fun ω => σ * Z ω) (fun _ => μ) ν)
    (hse : TendstoInMeasure μ (fun n ω => (se n ω)⁻¹) atTop (fun _ => σ⁻¹))
    (hm : ∀ n, AEMeasurable (fun ω => (se n ω)⁻¹) μ)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω |
      scale n * (estimate n ω - θ) / se n ω ∈ Set.Icc (-c) c}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) :=
  tendsto_measureReal_gaussian_interval
    (tendstoInDistribution_studentized hσ h hse hm) hZ c hc

end Econometrics.Statistics
