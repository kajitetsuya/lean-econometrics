module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distance consistency under separation

The target can contain more than one minimizer. Only the distance of a fitted point
to this set is controlled. In particular, zero distance implies membership in the
closure, and a single fit need not approximate every minimizer.
-/

@[expose] public section

namespace Econometrics.Estimation

open Filter MeasureTheory Set
open scoped Topology

/-- Consistency for profiled estimation.
Separation from a nonempty comparison set, a vanishing upper bound on the objective
gap and a negligible exceptional event give distance consistency. For a minimizer
set all comparators have the same value. The fit can lie in a row-dependent domain.
All tail bounds use outer measure, so a measurable optimizer is unnecessary. -/
theorem tendstoInMeasure_infDist_of_local_gap
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] {μ : Measure Ω}
    {est : ℕ → Ω → Θ} {S : Set Θ} {R : ℕ → Ω → ℝ}
    (Q : Θ → ℝ) (domain : ℕ → Set Θ) (bad : ℕ → Set Ω)
    (hS : S.Nonempty)
    (hSep : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ t ∈ domain n, ε ≤ Metric.infDist t S → ∀ u ∈ S, δ ≤ Q t - Q u)
    (hFit : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ω ∉ bad n →
      est n ω ∈ domain n ∧ ∀ u ∈ S, Q (est n ω) - Q u ≤ R n ω)
    (hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0))
    (hr : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => Metric.infDist (est n ω) S) atTop (fun _ => 0) := by
  obtain ⟨u, hu⟩ := hS
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hGap⟩ := hSep ε hε
  have hR := tendstoInMeasure_iff_dist.mp hr δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hBad.add hR) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hGap, hFit] with n hn hfit
  let B := {ω | δ ≤ dist (R n ω) 0}
  refine (measure_mono_ae (t := bad n ∪ B) ?_).trans (measure_union_le _ _)
  filter_upwards [hfit] with ω hw hd
  by_cases hb : ω ∈ bad n
  · exact Or.inl hb
  obtain ⟨ht, hq⟩ := hw hb
  have he : ε ≤ Metric.infDist (est n ω) S := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hd
  right
  change δ ≤ dist (R n ω) 0
  rw [Real.dist_eq, sub_zero]
  exact ((hn _ ht he u hu).trans (hq u hu)).trans (le_abs_self _)

end Econometrics.Estimation
