module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence in probability to deterministic limits
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Econometrics.Statistics

variable {Ω ι E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
  [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Continuity at a deterministic probability limit suffices for mapping that limit. -/
theorem tendstoInMeasure_continuousAt_const {x : ι → Ω → E} {a : E} {f : E → F}
    (hx : TendstoInMeasure μ x l (fun _ => a)) (hf : ContinuousAt f a) :
    TendstoInMeasure μ (fun n ω => f (x n ω)) l (fun _ => f a) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hx δ hδ) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hw
  exact le_of_not_gt (fun hsmall => (not_lt_of_ge hw) (hclose hsmall))

/-- Two deterministic probability limits can be combined without independence. -/
theorem tendstoInMeasure_prod_const {x : ι → Ω → E} {y : ι → Ω → F} {a : E} {b : F}
    (hx : TendstoInMeasure μ x l (fun _ => a))
    (hy : TendstoInMeasure μ y l (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => (x n ω, y n ω)) l (fun _ => (a, b)) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hsum := (tendstoInMeasure_iff_dist.mp hx ε hε).add
    (tendstoInMeasure_iff_dist.mp hy ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) ?_
  intro n
  apply le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hw
  change ε ≤ max (dist (x n ω) a) (dist (y n ω) b) at hw
  exact le_max_iff.mp hw

/-- A vanishing integrated square implies convergence in probability to zero. -/
theorem tendstoInMeasure_of_integral_square [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ}
    (hS : ∀ n, Integrable (fun ω => S n ω ^ 2) μ)
    (hlim : Tendsto (fun n => ∫ ω, S n ω ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ S atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  have hlim' := hlim.div_const (ε ^ 2)
  rw [zero_div] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => measureReal_nonneg) ?_
  intro n
  change μ.real {x | ε ≤ ‖S n x - 0‖} ≤ (∫ ω, S n ω ^ 2 ∂μ) / ε ^ 2
  rw [le_div_iff₀ (by positivity : 0 < ε ^ 2), mul_comm]
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (S n ω)) (hS n) (ε ^ 2))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  intro ω hω
  change ε ≤ ‖S n ω - 0‖ at hω
  change ε ^ 2 ≤ S n ω ^ 2
  have ha : ε ≤ |S n ω| := by simpa [Real.norm_eq_abs] using hω
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le ha 2

end Econometrics.Statistics


