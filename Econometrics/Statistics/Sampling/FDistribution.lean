module

public import Econometrics.Statistics.Sampling.FDistributionDefs
public import Mathlib.Probability.CDF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact calibration of the finite-dimensional central F law

A positive-degree chi-square variable has an atomless law because one Gaussian coordinate
remains atomless after squaring and shifting, even with all other coordinates held fixed.
Conditioning on the independent denominator then gives atomlessness of the F law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

@[expose] public section

namespace Econometrics.Statistics

private theorem gaussian_square_fiber_null (t c : ℝ) :
    gaussianReal 0 1 {x : ℝ | x ^ 2 + t = c} = 0 := by
  by_cases h : ({x : ℝ | x ^ 2 + t = c} : Set ℝ).Nonempty
  · obtain ⟨x₀, hx₀⟩ := h
    apply nonpos_iff_eq_zero.mp
    calc
      _ ≤ gaussianReal 0 1 ({x₀} ∪ {-x₀}) := by
        apply measure_mono
        intro x hx
        have hs : x ^ 2 = x₀ ^ 2 := add_right_cancel (hx.trans hx₀.symm)
        simpa [or_comm] using sq_eq_sq_iff_eq_or_eq_neg.mp hs
      _ = 0 := by
        apply measure_union_null
        · exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x₀)
        · exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton (-x₀))
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]

/-- The positive-degree chi-square law has no atoms. -/
theorem centralChiSquare_singleton (d : ℕ) (c : ℝ) : centralChiSquare (d + 1) {c} = 0 := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  let squares (p : ℝ × (Fin d → ℝ)) : ℝ := p.1 ^ 2 + sumSquares p.2
  have hSplit : MeasurePreserving split (standardNormalPi (Fin (d + 1)))
      ((gaussianReal 0 1).prod (standardNormalPi (Fin d))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0
  have hSquares : Measurable squares := by unfold squares; fun_prop
  have hfun : sumSquares (ι := Fin (d + 1)) = squares ∘ split := by
    funext x
    simp [squares, split, sumSquares, Fin.sum_univ_succ, Fin.tail]
  rw [centralChiSquare, hfun, ← Measure.map_map hSquares hSplit.measurable, hSplit.map_eq,
    Measure.map_apply hSquares (measurableSet_singleton c),
    Measure.prod_apply_symm (hSquares (measurableSet_singleton c))]
  change ∫⁻ y, gaussianReal 0 1 {x : ℝ | x ^ 2 + sumSquares y = c} ∂standardNormalPi (Fin d) = 0
  simp only [gaussian_square_fiber_null, lintegral_zero]

instance (d : ℕ) : NullSingletonClass (centralChiSquare (d + 1)) :=
  ⟨centralChiSquare_singleton d⟩

/-- At positive degrees of freedom, the chi-square denominator is nonzero almost surely. -/
theorem centralChiSquare_ae_ne_zero (s : ℕ) : ∀ᵐ y ∂centralChiSquare (s + 1), y ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.mp (centralChiSquare_singleton s 0)

/-- The F law at positive numerator and denominator degrees of freedom has no atoms. -/
theorem centralF_singleton (r s : ℕ) (c : ℝ) : centralF (r + 1) (s + 1) {c} = 0 := by
  have hMeas := measurable_fRatio (r + 1) (s + 1)
  rw [centralF, Measure.map_apply hMeas (measurableSet_singleton c),
    Measure.prod_apply_symm (hMeas (measurableSet_singleton c))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [centralChiSquare_ae_ne_zero s] with y hy
  let a : ℝ := (r + 1 : ℕ)
  let b : ℝ := (s + 1 : ℕ)
  have ha : a ≠ 0 := by positivity
  have hb : b ≠ 0 := by positivity
  apply nonpos_iff_eq_zero.mp
  calc
    _ ≤ centralChiSquare (r + 1) {c * (y / b) * a} := by
      apply measure_mono
      intro x hx
      change (x / a) / (y / b) = c at hx
      exact (div_eq_iff ha).mp ((div_eq_iff (div_ne_zero hy hb)).mp hx)
    _ = 0 := centralChiSquare_singleton r _

instance (r s : ℕ) : NullSingletonClass (centralF (r + 1) (s + 1)) :=
  ⟨centralF_singleton r s⟩

private theorem continuous_cdf_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun c => ?_
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hAtom : (cdf μ).measure {c} = 0 := by rw [measure_cdf]; exact measure_singleton c
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hAtom
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp hAtom)

/-- A probability law on the line with no atoms has an exact upper-tail critical
value at every interior level. -/
theorem exists_criticalValue_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c, μ.real (Set.Ioi c) = α := by
  have hLow := (tendsto_cdf_atBot μ).eventually (gt_mem_nhds (sub_pos.mpr hα₁))
  have hHigh := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds (sub_lt_self 1 hα₀))
  obtain ⟨c, hc⟩ := intermediate_value_univ₂_eventually₂ (continuous_cdf_of_nullSingletonClass μ)
    (continuous_const : Continuous fun _ : ℝ => 1 - α)
    (hLow.mono fun _ h => h.le) (hHigh.mono fun _ h => h.le)
  refine ⟨c, ?_⟩
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, hc]
  ring

/-- Every interior level has an exact upper-tail critical value for a central F statistic
with positive numerator and denominator degrees of freedom. -/
theorem exists_centralF_criticalValue (r s : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c, (centralF (r + 1) (s + 1)).real (Set.Ioi c) = α :=
  exists_criticalValue_of_nullSingletonClass _ hα₀ hα₁

end Econometrics.Statistics
