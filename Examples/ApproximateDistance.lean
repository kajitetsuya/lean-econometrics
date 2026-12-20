module

import Econometrics.Estimation.ApproximateRoot
import Econometrics.Inference.QuasiLikelihood
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-! # Minimum distance for a fold of the population mean

The sample loss is the distance from |X̄|. An additive numerical error shifts
the sample minimizer. The absolute-value target is nonregular at mean zero.
-/

open MeasureTheory ProbabilityTheory Filter Econometrics.Estimation Econometrics.Statistics
open scoped Topology
noncomputable section
namespace Econometrics.Examples.ApproximateDistance

abbrev Sample := ℕ → ℝ
def law (θ : ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal θ 4
local instance (θ : ℝ) : IsProbabilityMeasure (law θ) := by unfold law; infer_instance

def mean := locationMean (fun i (ω : Sample) => ω i)
def tol (n : ℕ) := 1 / ((n : ℝ) + 1)
def fit (n : ℕ) (ω : Sample) := |mean n ω| + tol n

theorem mean_meas (n : ℕ) : Measurable (mean n) := by
  unfold mean locationMean
  fun_prop

theorem mean_consistent (θ : ℝ) :
    TendstoInMeasure (law θ) mean atTop (fun _ => θ) := by
  refine misspecified_location_consistent (X := fun i (ω : Sample) => ω i)
    (fun i => measurable_pi_apply i) ?_ ?_
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal θ 4)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  · exact fun k => ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

/-- The optimization error bound holds against every comparator. -/
theorem optimization (n : ℕ) (ω : Sample) (t : ℝ) :
    dist (fit n ω) |mean n ω| ≤ dist t |mean n ω| + tol n := by
  have ht : 0 ≤ tol n := by unfold tol; positivity
  rw [fit, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht]
  exact le_add_of_nonneg_left dist_nonneg

theorem consistent (θ : ℝ) :
    TendstoInMeasure (law θ) fit atTop (fun _ => |θ|) := by
  refine tendstoInMeasure_of_approximate_minimizer
    (Q := fun t => dist t |θ|) (Qn := fun n ω t => dist t |mean n ω|)
    (U := fun n ω => dist (mean n ω) θ) (R := fun n _ => tol n)
    ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    exact ⟨ε, hε, fun t ht => by simpa using ht⟩
  · intro n
    refine Filter.Eventually.of_forall fun ω t => ?_
    rw [dist_comm t, dist_comm t]
    exact (abs_dist_sub_le _ _ _).trans (by
      simpa only [Real.dist_eq, sub_zero] using abs_dist_sub_le (mean n ω) θ 0)
  · exact fun n => Filter.Eventually.of_forall fun ω => optimization n ω |θ|
  · simpa using tendstoInMeasure_continuousAt_const (f := fun x : ℝ => dist x θ)
      (mean_consistent θ) (by fun_prop)
  · exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- A flat objective makes every point an exact minimizer. -/
theorem flat_failure : ¬ SeparatedMinimum (fun _ : ℝ => (0 : ℝ)) 0 := by
  intro h
  obtain ⟨δ, hδ, he⟩ := h 1 zero_lt_one
  exact (not_le_of_gt hδ) (by simpa using he 1 (by norm_num [Real.dist_eq]))

#print axioms consistent
#print axioms flat_failure
end Econometrics.Examples.ApproximateDistance
