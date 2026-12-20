module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Observing training cells under i.i.d. sampling
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal

namespace Econometrics.Statistics

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- Each selected training observation misses the cell with the same probability. -/
theorem measure_trainingCell_absent (obs : ℕ → Ω → X) (hIndep : iIndepFun obs μ)
    (hObs : ∀ i, Measurable (obs i)) (hLaw : ∀ i, HasLaw (obs i) P μ)
    {n : ℕ} (idx : Fin n → ℕ) (hi : Function.Injective idx)
    (cell : Set X) (hCell : MeasurableSet cell) :
    μ {ω | ∀ j, obs (idx j) ω ∉ cell} = (P cellᶜ) ^ n := by
  let s (j : Fin n) : Set Ω := (obs (idx j)) ⁻¹' cellᶜ
  have hsets (j : Fin n) : MeasurableSet[MeasurableSpace.comap (obs (idx j)) ‹MeasurableSpace X›] (s j) :=
    ⟨cellᶜ, hCell.compl, rfl⟩
  have hCommon (j : Fin n) : μ (s j) = P cellᶜ := by
    rw [← (hLaw (idx j)).map_eq, Measure.map_apply (hObs _) hCell.compl]
  have he : {ω | ∀ j, obs (idx j) ω ∉ cell} = ⋂ j, s j := by ext ω; simp [s]
  rw [he, (hIndep.precomp hi).meas_iInter hsets]
  simp [hCommon]

omit [IsProbabilityMeasure μ] in
/-- Every fixed cell of positive probability appears in a growing training set
with probability tending to one, for arbitrary injective sample selections. -/
theorem tendsto_trainingCell_absent (obs : ℕ → Ω → X) (hIndep : iIndepFun obs μ)
    (hObs : ∀ i, Measurable (obs i)) (hLaw : ∀ i, HasLaw (obs i) P μ)
    (idx : (n : ℕ) → Fin n → ℕ) (hi : ∀ n, Function.Injective (idx n))
    (cell : Set X) (hCell : MeasurableSet cell) (hPos : 0 < P cell) :
    Tendsto (fun n => μ {ω | ∀ j, obs (idx n j) ω ∉ cell}) atTop (𝓝 0) := by
  simp_rw [measure_trainingCell_absent obs hIndep hObs hLaw _ (hi _) cell hCell]
  apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
  rw [measure_compl hCell (measure_ne_top _ _), measure_univ]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hPos.ne'

omit [IsProbabilityMeasure μ] in
/-- Equality apart from an event whose probability vanishes yields a negligible
difference, even for normalized statistics. -/
theorem tendstoInMeasure_sub_of_equal_outside (x y : ℕ → Ω → ℝ) (scale : ℕ → ℝ)
    (bad : ℕ → Set Ω) (hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0))
    (hEq : ∀ n ω, ω ∉ bad n → x n ω = y n ω) :
    TendstoInMeasure μ (fun n ω => scale n * (x n ω - y n ω)) atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBad (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  by_contra hb
  change ε ≤ dist (scale n * (x n ω - y n ω)) 0 at hω
  simp [hEq n ω hb, hε.not_ge] at hω

end Econometrics.Statistics
