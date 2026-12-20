module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-! # Cluster sums with negligible maximal size

The deterministic normalization is inside each cluster contribution.
No restriction is placed on dependence of the individual observations
within a cluster. At a candidate parameter, use the observed cluster score.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace Econometrics.Statistics.IndependentClusters

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite-sample bound from the maximal envelope. Pairwise independence
of the squared variables is sufficient for the variance argument. Local
derivation from the variance sum and Chebyshev inequalities. -/
theorem variance_sum_squares_le (X : ℕ → Ω → ℝ) (n : ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (b : ℝ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b) :
    Var[fun ω => ∑ i ∈ Finset.range n, X i ω ^ 2; μ] ≤
      b^2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ := by
  let Y := fun i ω => X i ω ^ 2
  have hy (i : ℕ) : MemLp (Y i) 2 μ := by
    refine MemLp.of_bound ((hm i).pow_const 2).aestronglyMeasurable (b^2) ?_
    filter_upwards [hb i] with ω hω
    simpa only [Y,Real.norm_eq_abs,abs_pow,sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hi' : iIndepFun Y μ :=
    hi.comp (fun _ (x : ℝ) => x^2) (fun _ => measurable_id.pow_const 2)
  have he : (fun ω => ∑ i ∈ Finset.range n, X i ω ^ 2) =
      ∑ i ∈ Finset.range n, Y i := by ext; simp [Y]
  rw [he, IndepFun.variance_sum (fun i _ => hy i)
    (fun i _ j _ hij => hi'.indepFun hij), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (variance_le_expectation_sq (hy i).aestronglyMeasurable).trans
  rw [← integral_const_mul]
  refine integral_mono_ae (hy i).integrable_sq
    (((hy i).integrable (by norm_num)).const_mul _) ?_
  filter_upwards [hb i] with ω hω
  have hh : X i ω ^ 2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  exact (sq (X i ω ^ 2)).le.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

/-- For centered scores the sum of squares is a feasible variance estimate.
The inputs allow unequal cluster sizes and row-specific envelopes.  -/
theorem squares_consistent (X : ℕ → ℕ → Ω → ℝ)
    (hm : ∀ n i, Measurable (X n i)) (hi : ∀ n, iIndepFun (X n) μ)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ n i, ∀ᵐ ω ∂μ, |X n i ω| ≤ b n)
    {v : ℝ} (hv : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ ω, X n i ω ^ 2 ∂μ)
      atTop (𝓝 v)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ Finset.range n, X n i ω ^ 2) atTop (fun _ => v) := by
  let m := fun n => ∑ i ∈ Finset.range n, ∫ ω, X n i ω ^ 2 ∂μ
  let Y := fun n ω => ∑ i ∈ Finset.range n, X n i ω ^ 2
  have hz (n i : ℕ) : MemLp (fun ω => X n i ω ^ 2) 2 μ := by
    refine MemLp.of_bound ((hm n i).pow_const 2).aestronglyMeasurable ((b n)^2) ?_
    filter_upwards [hbound n i] with ω hω
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hY (n : ℕ) : MemLp (Y n) 2 μ := memLp_finsetSum _ (fun i _ => hz n i)
  have hm' (n : ℕ) : μ[Y n] = m n :=
    integral_finsetSum _ (fun i _ => (hz n i).integrable (by norm_num))
  refine tendstoInMeasure_iff_dist.mpr fun ε he => ?_
  have hu : Tendsto (fun n => ENNReal.ofReal ((b n)^2*m n/(ε/2)^2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, ENNReal.ofReal_zero, m, Function.comp_def]
      using (ENNReal.continuous_ofReal.tendsto _).comp (((hb.pow 2).mul hv).div_const ((ε/2)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [Metric.tendsto_nhds.mp hv _ (half_pos he)] with n hn
  have hc := meas_ge_le_variance_div_sq (hY n) (half_pos he)
  rw [hm' n] at hc
  refine (measure_mono ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (variance_sum_squares_le _ n (hm n) (hi n) _ (hbound n))
      (sq_nonneg _))))
  intro ω hω
  change ε ≤ dist (Y n ω) v at hω
  change ε/2 ≤ |Y n ω - m n|
  rw [← Real.dist_eq]
  change dist (m n) v < ε/2 at hn
  linarith [dist_triangle (Y n ω) (m n) v]

end Econometrics.Statistics.IndependentClusters
