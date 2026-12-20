module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Moments.Variance
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sample averages with finite covariance range

A common mean, a uniform variance bound and zero covariance beyond a fixed lag
suffice. Neither joint stationarity nor independent observations are required.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Disjoint triples of innovations are independent, so measurable transforms
of the triples are independent as well. -/
theorem indepFun_triplet (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε μ)
    (hm : ∀ i, AEMeasurable (ε i) μ) (i j : ℕ) (h : i + 2 < j) :
    IndepFun (fun ω => (ε i ω, ε (i+1) ω, ε (i+2) ω))
      (fun ω => (ε j ω, ε (j+1) ω, ε (j+2) ω)) μ := by
  let block (k : ℕ) := Finset.Icc k (k+2)
  have hd : Disjoint (block i) (block j) := by
    apply Finset.disjoint_left.mpr
    intro l hl hl'
    exact (not_le.mpr h) ((Finset.mem_Icc.mp hl').1.trans (Finset.mem_Icc.mp hl).2)
  let f (k : ℕ) (z : ↥(block k) → ℝ) :=
    (z ⟨k, Finset.mem_Icc.mpr (by omega)⟩,
     z ⟨k+1, Finset.mem_Icc.mpr (by omega)⟩,
     z ⟨k+2, Finset.mem_Icc.mpr (by omega)⟩)
  have hf (k : ℕ) : Measurable (f k) := by unfold f; fun_prop
  exact (hi.indepFun_finset₀ _ _ hd hm).comp (hf i) (hf j)

/-- Shifting a window of three i.i.d. observations preserves its law. -/
theorem identDistrib_triplet (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε μ)
    (hid : ∀ i, IdentDistrib (ε i) (ε 0) μ μ) (i : ℕ) :
    IdentDistrib (fun ω => (ε i ω, ε (i+1) ω, ε (i+2) ω))
      (fun ω => (ε 0 ω, ε 1 ω, ε 2 ω)) μ μ := by
  have hm (k : ℕ) := (hid k).aemeasurable_fst
  have hp := ((hid (i+1)).trans (hid 1).symm).prodMk ((hid (i+2)).trans (hid 2).symm)
    (hi.indepFun (by omega)) (hi.indepFun (by omega))
  exact (hid i).prodMk hp
    (hi.indepFun_prodMk₀ hm (i+1) (i+2) i (by omega) (by omega)).symm
    (hi.indepFun_prodMk₀ hm 1 2 0 (by omega) (by omega)).symm

/-- Variance of the average is bounded by the maximum number of possible
nonzero entries per covariance row times the variance bound, divided by n. -/
theorem covarianceRange_variance (X : ℕ → Ω → ℝ) (m : ℕ) (V : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hv : ∀ i, Var[X i; μ] ≤ V)
    (hc : ∀ i j, i + m < j → cov[X i, X j; μ] = 0) (n : ℕ) (hn : 0 < n) :
    Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω; μ] ≤
      (2 * (m : ℝ) + 1) * V / n := by
  have hV : 0 ≤ V := (variance_nonneg _ _).trans (hv 0)
  have hrow (i : ℕ) :
      ∑ j ∈ Finset.range n, cov[X i, X j; μ] ≤ (2 * (m : ℝ) + 1) * V := by
    let s := (Finset.range n).filter fun j => j ∈ Finset.Icc (i-m) (i+m)
    have hcard : s.card ≤ 2*m+1 := by
      have hs : s ⊆ Finset.Icc (i-m) (i+m) := fun _ h => (Finset.mem_filter.mp h).2
      apply (Finset.card_le_card hs).trans
      rw [Nat.card_Icc]
      omega
    have hzero (j : ℕ) (hj : j ∈ Finset.range n) (hj' : j ∉ s) :
        cov[X i, X j; μ] = 0 := by
      simp only [s, Finset.mem_filter, hj, true_and, Finset.mem_Icc] at hj'
      by_cases h : i + m < j
      · exact hc i j h
      rw [covariance_comm]
      exact hc j i (by omega)
    rw [← Finset.sum_subset (show s ⊆ Finset.range n from Finset.filter_subset _ _) hzero]
    calc
      _ ≤ ∑ _j ∈ s, V := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := variance_nonneg (X i - X j) μ
        rw [variance_sub (hX i) (hX j)] at h
        linarith [hv i, hv j]
      _ = (s.card : ℝ) * V := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hV
  rw [variance_const_mul, variance_fun_sum' (fun i _ => hX i)]
  calc
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i ∈ Finset.range n, (2 * (m : ℝ) + 1) * V :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hrow i)) (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp

/-- Weak law with a fixed covariance range, via the finite-sample bound. -/
theorem covarianceRange_lln (X : ℕ → Ω → ℝ) (m : ℕ) (a V : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (ha : ∀ i, ∫ ω, X i ω ∂μ = a)
    (hv : ∀ i, Var[X i; μ] ≤ V)
    (hc : ∀ i j, i + m < j → cov[X i, X j; μ] = 0) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => a) := by
  refine tendstoInMeasure_iff_norm.mpr fun ε hε => ?_
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (((2 * (m : ℝ) + 1) * V / n) / ε^2))
      atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (2 * (m : ℝ) + 1) * V)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := ht.div_const (ε^2)
    rw [zero_div] at h
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hlp : MemLp (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) 2 μ :=
    (memLp_finsetSum (Finset.range n) fun i _ => hX i).const_mul _
  have hmean : (∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω ∂μ) = a := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp only [ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (by positivity) _
  have h := meas_ge_le_variance_div_sq hlp hε
  rw [hmean] at h
  simp_rw [Real.norm_eq_abs]
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (covarianceRange_variance X m V hX hv hc n hn) (sq_nonneg _)))

/-- The average tracks the deterministic average of the time-specific means.
The latter need not converge and the individual laws may all differ. -/
theorem covarianceRange_centered_lln (X : ℕ → Ω → ℝ) (m : ℕ) (V : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hv : ∀ i, Var[X i; μ] ≤ V)
    (hc : ∀ i j, i + m < j → cov[X i, X j; μ] = 0) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ w, X i w ∂μ)
      atTop (fun _ => 0) := by
  let Y (i : ℕ) (ω : Ω) := X i ω - ∫ w, X i w ∂μ
  have hI (i : ℕ) : Integrable (X i) μ := (hX i).integrable (by norm_num)
  have hy (i : ℕ) : MemLp (Y i) 2 μ := (hX i).sub (memLp_const _)
  have ha (i : ℕ) : (∫ w, Y i w ∂μ) = 0 := by
    unfold Y
    rw [integral_sub (hI i) (integrable_const _)]
    simp
  have hyv (i : ℕ) : Var[Y i; μ] ≤ V := by
    unfold Y
    rw [variance_sub_const (hX i).aestronglyMeasurable]
    exact hv i
  have hyc (i j : ℕ) (h : i+m < j) : cov[Y i, Y j; μ] = 0 := by
    simp only [Y, sub_eq_add_neg]
    rw [covariance_add_const_left (hI i), covariance_add_const_right (hI j), hc i j h]
  simpa only [Y, Finset.sum_sub_distrib, mul_sub] using covarianceRange_lln Y m 0 V hy ha hyv hyc

end Econometrics.Statistics
