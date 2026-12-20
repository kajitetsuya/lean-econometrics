module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Econometrics.Statistics.Sampling.VaryingOrder
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Weak laws from covariance row bounds

The observations can have different means. An absolute covariance envelope
that tends to zero suffices even when its series diverges.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology
namespace Econometrics.Statistics

section Rows
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

/-- Chebyshev transfer for a sequence of changing experiments. -/
theorem negligibleAlong_of_variance {T : (n : ℕ) → Ω n → ℝ}
    (h : ∀ n, MemLp (T n) 2 (P n))
    (hv : Tendsto (fun n => Var[T n; P n]) atTop (𝓝 0)) :
    NegligibleAlong P (fun n ω => T n ω - ∫ u, T n u ∂P n) := by
  intro ε he
  have ht := hv.div_const (ε^2)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) ?_
  intro n
  simp only [Real.norm_eq_abs, measureReal_def]
  have hb := meas_ge_le_variance_div_sq (h n) he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))

/-- The scaled total *signed* covariance suffices. The row size, indices,
weights (absorbed into the summands), and dependence pattern may change.
No common mean or uniform bound on the covariance rows is required. -/
theorem covarianceSum_centered_lln {I : ℕ → Type*}
    (s : (n : ℕ) → Finset (I n)) (a : ℕ → ℝ)
    (Y : (n : ℕ) → I n → Ω n → ℝ)
    (h : ∀ n, ∀ i ∈ s n, MemLp (Y n i) 2 (P n))
    (hv : Tendsto (fun n => a n ^ 2 *
      ∑ i ∈ s n, ∑ j ∈ s n, cov[Y n i, Y n j; P n]) atTop (𝓝 0)) :
    NegligibleAlong P (fun n ω => a n * ∑ i ∈ s n, Y n i ω -
      a n * ∑ i ∈ s n, ∫ u, Y n i u ∂P n) := by
  let T (n : ℕ) (ω : Ω n) := a n * ∑ i ∈ s n, Y n i ω
  have hT (n : ℕ) : MemLp (T n) 2 (P n) :=
    (memLp_finsetSum (s n) (h n)).const_mul _
  have hvar (n : ℕ) : Var[T n; P n] =
      a n ^ 2 * ∑ i ∈ s n, ∑ j ∈ s n, cov[Y n i, Y n j; P n] := by
    unfold T
    rw [variance_const_mul, variance_fun_sum' (h n)]
  have hmean (n : ℕ) : (∫ u, T n u ∂P n) = a n * ∑ i ∈ s n, ∫ u, Y n i u ∂P n := by
    unfold T
    rw [integral_const_mul, integral_finsetSum _ (fun i hi => (h n i hi).integrable one_le_two)]
  have hh := negligibleAlong_of_variance hT (by simpa only [hvar] using hv)
  simp_rw [hmean] at hh
  exact hh
end Rows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (X : ℕ → Ω → ℝ)

/-- Each absolute covariance row of the first n observations has sum at most R. -/
theorem covarianceRow_variance (hX : ∀ i, MemLp (X i) 2 μ) {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : ∀ i < n, ∑ j ∈ Finset.range n, |cov[X i, X j; μ]| ≤ R) :
    Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω; μ] ≤ R / n := by
  rw [variance_const_mul, variance_fun_sum' (fun i _ => hX i)]
  calc
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i ∈ Finset.range n, R := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
      exact le_trans (Finset.sum_le_sum (fun _ _ => le_abs_self _))
        (hR i (Finset.mem_range.mp hi))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp

/-- With sublinear row bounds the sample average tracks the average of its means.
Neither stationarity nor convergence of the deterministic means is required. -/
theorem covarianceRow_centered_lln (hX : ∀ i, MemLp (X i) 2 μ)
    (R : ℕ → ℝ) (hR : ∀ n, ∀ i < n, ∑ j ∈ Finset.range n, |cov[X i, X j; μ]| ≤ R n)
    (hr : Tendsto (fun n => R n / (n : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ w, X i w ∂μ)
      atTop (fun _ => 0) := by
  let M (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have hM (n : ℕ) : MemLp (M n) 2 μ :=
    (memLp_finsetSum (Finset.range n) fun i _ => hX i).const_mul _
  have hl : Tendsto (fun n => Var[M n; μ]) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (.of_forall fun _ => variance_nonneg _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using covarianceRow_variance X hX hn (hR n)
  have hs : TendstoInMeasure μ (fun n ω => M n ω - ∫ w, M n w ∂μ)
      atTop (fun _ => 0) := by
    exact negligibleAlong_const_iff.mp
      (negligibleAlong_of_variance (P := fun _ => μ) (T := M) hM hl)
  have he (n : ℕ) : (∫ w, M n w ∂μ) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ w, X i w ∂μ := by
    unfold M
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
  simp_rw [he] at hs
  exact hs

/-- Each absolute lag occurs at most twice within a fixed row. -/
theorem sum_dist_le_twice (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {i n : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, g (Nat.dist i j) ≤ 2 * ∑ k ∈ Finset.range n, g k := by
  have hmap : ∀ j ∈ Finset.range n, Nat.dist i j ∈ Finset.range n := by
    intro j hj
    simp only [Finset.mem_range, Nat.dist] at hj ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to' (g := Nat.dist i) hmap g, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let s := (Finset.range n).filter fun j => Nat.dist i j = k
  have hsub : s ⊆ {i - k, i + k} := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold Nat.dist at he
    omega
  have hcard : s.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg k)

/-- Uniform covariance decay implies a weak law for the centered average.
Only g(k) → 0 is needed. In particular, g(k) may be proportional to 1/(k+1). -/
theorem covarianceDecay_centered_lln (hX : ∀ i, MemLp (X i) 2 μ)
    (g : ℕ → ℝ) (hc : ∀ i j, |cov[X i, X j; μ]| ≤ g (Nat.dist i j))
    (hg : Tendsto g atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ w, X i w ∂μ)
      atTop (fun _ => 0) := by
  have hpos (k : ℕ) : 0 ≤ g k := by
    have h := (abs_nonneg _).trans (hc 0 k)
    simpa [Nat.dist] using h
  refine covarianceRow_centered_lln X hX (fun n => 2 * ∑ k ∈ Finset.range n, g k) ?_ ?_
  · intro n i hi
    exact (Finset.sum_le_sum (fun j _ => hc i j)).trans (sum_dist_le_twice g hpos hi)
  · simpa only [mul_div_assoc, ← div_eq_inv_mul, mul_zero] using hg.cesaro.const_mul 2

/-- A shared shock persists at every lag but is attenuated over time. For positive
shock variance all pairwise covariances are nonzero. -/
theorem attenuated_common_shock (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z ω / (i + (1:ℝ)) -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ w, Z w / (i + (1:ℝ)) ∂μ)
      atTop (fun _ => 0) := by
  refine covarianceDecay_centered_lln (fun i ω => Z ω / (i + (1:ℝ)))
    (fun i => by simpa only [div_eq_mul_inv] using hZ.mul_const (i + (1:ℝ))⁻¹) (fun k => Var[Z;μ] / (k + (1:ℝ))) ?_ ?_
  · intro i j
    rw [covariance_fun_div_left, covariance_fun_div_right, covariance_self hZ.aemeasurable,
      div_div]
    have hl : (Nat.dist i j : ℝ) ≤ i + (j : ℝ) := by
      exact_mod_cast (show Nat.dist i j ≤ i + j by unfold Nat.dist; omega)
    have hv := variance_nonneg Z μ
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hv (by positivity) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j)])
  · simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Var[Z;μ])

end Econometrics.Statistics
