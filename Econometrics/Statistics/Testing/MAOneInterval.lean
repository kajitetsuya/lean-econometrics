module

public import Econometrics.Statistics.Sampling.MAOneRaw
public import Econometrics.Statistics.Sampling.MAOneLag
public import Econometrics.Statistics.Testing.NormalInterval
import Mathlib.Tactic.Ring

/-! # Feasible intervals for the mean of a first-order moving average

The interval uses the observed prefix alone. Neither the coefficient nor
the innovation variance enters the rule. Clipping the estimated long-run
variance at zero does not change its probability limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology
noncomputable section
namespace Econometrics.Statistics.MAOne

variable {Ω : Type*}

/-- Sample-centered lag products with unit weight on lag one, clipped at zero. -/
def estimatedLRV (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  max 0 (bartlettSampleLag X n 0 ω + 2 * bartlettSampleLag X n 1 ω)

def interval (X : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  normalContrastInterval (scoreSampleMean X n ω) (estimatedLRV X n ω) (Real.sqrt n) α

theorem prefix_congr {X X' : ℕ → Ω → ℝ} {n : ℕ} {ω ω' : Ω}
    (h : ∀ i < n, X i ω = X' i ω') :
    estimatedLRV X n ω = estimatedLRV X' n ω' ∧
    ∀ α, interval X α n ω = interval X' α n ω' := by
  have he : scoreSampleMean X n ω = scoreSampleMean X' n ω' := by
    unfold scoreSampleMean
    congr 1
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)
  have hv : estimatedLRV X n ω = estimatedLRV X' n ω' := by
    rw [estimatedLRV, estimatedLRV, bartlettSampleLag_prefix (k := 0) h,
      bartlettSampleLag_prefix (k := 1) h]
  exact ⟨hv, fun α => by rw [interval, interval, he, hv]⟩

theorem interval_of_zero {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hz : estimatedLRV X n ω = 0) (α : ℝ) : interval X α n ω = univ := by
  simp [interval, normalContrastInterval, hz]

variable [MeasurableSpace Ω]

theorem measurable_estimatedLRV {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (estimatedLRV X n) :=
  measurable_const.max ((measurable_bartlettSampleLag hm n 0).add
    (measurable_const.mul (measurable_bartlettSampleLag hm n 1)))

theorem measurable_membership {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (α θ : ℝ) (n : ℕ) : MeasurableSet {ω | θ ∈ interval X α n ω} := by
  have h : Measurable (scoreSampleMean X n) := by unfold scoreSampleMean; fun_prop
  exact measurableSet_mem_normalContrastInterval h (measurable_estimatedLRV hm n)
    (Real.sqrt n) α θ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ}
  (θ b : ℝ) (h : Innovations ε μ) (h₄ : MemLp (ε 0) 4 μ)

include h h₄

theorem lag_zero_consistent :
    TendstoInMeasure μ (fun n => bartlettSampleLag (process θ b ε) n 0) atTop
      (fun _ => (1+b^2) * Var[ε 0; μ]) :=
  bartlettSampleLag_consistent _ 0 θ _ (mean_lln θ b h) (mean_lln θ b h)
    (raw_zero_lln θ b h h₄)

theorem lag_one_consistent :
    TendstoInMeasure μ (fun n => bartlettSampleLag (process θ b ε) n 1) atTop
      (fun _ => b * Var[ε 0; μ]) :=
  bartlettSampleLag_consistent _ 1 θ _ (mean_lln θ b h) (shifted_mean_lln θ b h)
    (raw_one_lln θ b h h₄)

theorem estimatedLRV_consistent :
    TendstoInMeasure μ (estimatedLRV (process θ b ε)) atTop
      (fun _ => lrv b Var[ε 0; μ]) := by
  let f (p : ℝ × ℝ) := max 0 (p.1 + 2*p.2)
  have hc : Continuous f := by unfold f; fun_prop
  have hp := tendstoInMeasure_prod_const (lag_zero_consistent θ b h h₄)
    (lag_one_consistent θ b h h₄)
  have ht := tendstoInMeasure_continuousAt_const (f := f) hp hc.continuousAt
  have he : f ((1+b^2) * Var[ε 0; μ], b * Var[ε 0; μ]) = lrv b Var[ε 0; μ] := by
    change max 0 ((1+b^2) * Var[ε 0; μ] + 2 * (b * Var[ε 0; μ])) = _
    have heq : (1+b^2) * Var[ε 0; μ] + 2 * (b * Var[ε 0; μ]) = lrv b Var[ε 0; μ] := by
      unfold lrv; ring
    rw [heq, lrv, max_eq_right (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))]
  rw [he] at ht
  exact ht

theorem zero_estimate_negligible (hb : 1+b ≠ 0) (hv : 0 < Var[ε 0; μ]) :
    Tendsto (fun n => μ.real {ω | estimatedLRV (process θ b ε) n ω ≤ 0}) atTop (𝓝 0) :=
  tendsto_measureReal_nonpos_of_tendstoInMeasure (lrv_pos b hb hv)
    (estimatedLRV_consistent θ b h h₄)

/-- Pointwise coverage with a positive long-run variance and no Gaussian
assumption on innovations. -/
theorem coverage (hb : 1+b ≠ 0) (hv : 0 < Var[ε 0; μ]) {α : ℝ}
    (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun n => μ.real {ω | θ ∈ interval (process θ b ε) α n ω})
      atTop (𝓝 (1-α)) := by
  have hp := lrv_pos b hb hv
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  refine normalContrastInterval_coverage (scoreSampleMean (process θ b ε))
    (estimatedLRV (process θ b ε)) (fun n => Real.sqrt n) θ hα hα'
    (Real.sqrt_pos.mpr hp) hr (mean_clt θ b h hb) ?_
    (measurable_estimatedLRV (process_measurable θ b h)) (HasLaw.id (μ := gaussianReal 0 1))
  rw [Real.sq_sqrt hp.le]
  exact estimatedLRV_consistent θ b h h₄

end Econometrics.Statistics.MAOne
