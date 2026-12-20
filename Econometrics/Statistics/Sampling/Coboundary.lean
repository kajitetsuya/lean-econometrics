module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Terminal limits under a coboundary approximation

Indexing increments by k and k+1 makes the endpoint remainder H 0 - H n explicit.
-/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace Econometrics.Statistics

/-- The coboundary terms telescope at every finite sample size. -/
theorem sum_coboundary {Ω : Type*} (D H : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, (D k ω + H k ω - H (k + 1) ω)) =
      (∑ k ∈ Finset.range n, D k ω) + H 0 ω - H n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- A normalized terminal sum differs from its approximating sum by its scaled endpoints. -/
theorem normalized_sum_coboundary {Ω : Type*} (D H : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, (D k ω + H k ω - H (k + 1) ω)) =
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, D k ω) +
        (Real.sqrt n)⁻¹ * (H 0 ω - H n ω) := by
  rw [sum_coboundary]
  ring

/-- A negligible endpoint remainder transfers a terminal distributional limit. -/
theorem tendstoInDistribution_coboundary
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D H : ℕ → Ω → ℝ) (Z : Ω' → ℝ)
    (hlimit : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, D k ω) atTop Z
      (fun _ => μ) ν)
    (hremainder : TendstoInMeasure μ
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (H 0 ω - H n ω)) atTop (fun _ => 0))
    (hmeas : ∀ n : ℕ, AEMeasurable (fun ω => (Real.sqrt n)⁻¹ * (H 0 ω - H n ω)) μ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ∑ k ∈ Finset.range n, (D k ω + H k ω - H (k + 1) ω))
      atTop Z (fun _ => μ) ν := by
  have ht := hlimit.add_of_tendstoInMeasure_const hremainder hmeas
  change TendstoInDistribution
    (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, D k ω) +
      (Real.sqrt n)⁻¹ * (H 0 ω - H n ω)) atTop (fun ω => Z ω + 0) (fun _ => μ) ν at ht
  simpa only [add_zero, normalized_sum_coboundary] using ht

end Econometrics.Statistics
