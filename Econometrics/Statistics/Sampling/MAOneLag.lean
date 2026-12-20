module

public import Econometrics.Statistics.Sampling.Bartlett
public import Econometrics.Statistics.Sampling.ProbabilityLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sample centering at a fixed lag

For any process, LLNs for first and second moments imply convergence of the
sample-centered lag product. The covariance uses n in the denominator although
only n−k pairs are available.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Econometrics.Statistics

variable {Ω : Type*}

theorem bartlettSampleLag_prefix {X X' : ℕ → Ω → ℝ} {n k : ℕ} {ω ω' : Ω}
    (h : ∀ i < n, X i ω = X' i ω') :
    bartlettSampleLag X n k ω = bartlettSampleLag X' n k ω' := by
  have he : scoreSampleMean X n ω = scoreSampleMean X' n ω' := by
    unfold scoreSampleMean
    congr 1
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)
  unfold bartlettSampleLag
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [he, h i (by omega), h (i+k) (by omega)]

theorem measurable_bartlettSampleLag [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (n k : ℕ) :
    Measurable (bartlettSampleLag X n k) := by
  unfold bartlettSampleLag scoreSampleMean
  fun_prop

private theorem ratio_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n-k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n by omega)).ne'
  rw [Nat.cast_sub hn.le, sub_div, div_self hp]

private theorem centered_eq (X : ℕ → Ω → ℝ) (k n : ℕ) (hk : k < n) (ω : Ω) :
    bartlettSampleLag X n k ω =
      (((n-k : ℕ) : ℝ) / n) * (scoreSampleMean (fun i η => X i η * X (i+k) η) (n-k) ω -
        scoreSampleMean X n ω * (scoreSampleMean X (n-k) ω +
          scoreSampleMean (fun i => X (i+k)) (n-k) ω) + scoreSampleMean X n ω ^ 2) := by
  have hp : ((n-k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)).ne'
  let m := scoreSampleMean X n ω
  have he i : (X i ω - m) * (X (i+k) ω - m) =
      X i ω * X (i+k) ω - m * (X i ω + X (i+k) ω) + m ^ 2 := by ring
  unfold bartlettSampleLag
  change (∑ i ∈ Finset.range (n-k), (X i ω - m) * (X (i+k) ω - m)) / n = _
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n by omega)).ne'
  simp only [m, scoreSampleMean]
  field_simp

/-- Fixed-lag covariance consistency from the raw LLNs; no stationarity assumption
beyond the specified limits is needed. -/
theorem bartlettSampleLag_consistent [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (k : ℕ) (θ γ : ℝ)
    (hm : TendstoInMeasure μ (scoreSampleMean X) atTop (fun _ => θ))
    (hs : TendstoInMeasure μ (scoreSampleMean (fun i => X (i+k))) atTop (fun _ => θ))
    (hp : TendstoInMeasure μ (scoreSampleMean (fun i ω => X i ω * X (i+k) ω)) atTop
      (fun _ => γ + θ^2)) :
    TendstoInMeasure μ (fun n => bartlettSampleLag X n k) atTop (fun _ => γ) := by
  have hcount : TendstoInMeasure μ (fun (n : ℕ) (_ : Ω) => ((n-k : ℕ) : ℝ) / n)
      atTop (fun _ => 1) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => ratio_limit k)
  have hlag := tendsto_sub_atTop_nat k
  let F (p : ℝ × ℝ × ℝ × ℝ × ℝ) :=
    p.1 * (p.2.1 - p.2.2.1 * (p.2.2.2.1 + p.2.2.2.2) + p.2.2.1 ^ 2)
  have hF : Continuous F := by unfold F; fun_prop
  have h := tendstoInMeasure_continuousAt_const (f := F)
    (tendstoInMeasure_prod_const hcount (tendstoInMeasure_prod_const (hp.comp hlag)
      (tendstoInMeasure_prod_const hm (tendstoInMeasure_prod_const
        (hm.comp hlag) (hs.comp hlag))))) hF.continuousAt
  have he : F (1, γ + θ^2, θ, θ, θ) = γ := by unfold F; ring
  rw [he] at h
  refine h.congr' ?_ (Filter.EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Filter.Eventually.of_forall fun ω => (centered_eq X k n hn ω).symm

end Econometrics.Statistics
