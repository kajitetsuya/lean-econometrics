module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Finite randomization p-values

The upper-tail probability includes ties. The design can assign unequal masses.
-/

@[expose] public section

open MeasureTheory

namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The design probability of a statistic at least as large as its observed value. -/
noncomputable def randomizationPValue (μ : Measure Ω) (statistic : Ω → ℝ) (z : Ω) : ℝ :=
  μ.real {w | statistic z ≤ statistic w}

/-- Finite upper-tail p-values have rejection probability at most the nominal level. -/
theorem measureReal_randomizationPValue_le [Finite Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (statistic : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {z | randomizationPValue μ statistic z ≤ α} ≤ α := by
  classical
  let reject : Set Ω := {z | randomizationPValue μ statistic z ≤ α}
  by_cases h : reject.Nonempty
  · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image reject statistic (Set.toFinite _) h
    have hsub : reject ⊆ {w | statistic z ≤ statistic w} := fun w hw => hmin w hw
    exact (measureReal_mono hsub).trans hz
  · have hempty : reject = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change μ.real reject ≤ α
    rw [hempty, measureReal_empty]
    exact hα

/-- A constant statistic has p-value one, including every tie. -/
theorem randomizationPValue_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) (z : Ω) :
    randomizationPValue μ (fun _ => c) z = 1 := by
  simp [randomizationPValue]

end Econometrics.Statistics
