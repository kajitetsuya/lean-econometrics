module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Confidence sets by test inversion

A family of rejection regions defines a confidence procedure by retaining the parameter
values whose tests do not reject. A level bound under each null law yields a coverage
bound uniform over the same laws, which may include different nuisance parameters.
-/

@[expose] public section

open MeasureTheory

namespace Econometrics.Statistics

variable {Ω Θ ι : Type*}

/-- The confidence set consists of the parameter values whose rejection regions omit `ω`. -/
def invertTests (reject : Θ → Set Ω) (ω : Ω) : Set Θ :=
  {θ | ω ∉ reject θ}

@[simp]
theorem mem_invertTests {reject : Θ → Set Ω} {θ : Θ} {ω : Ω} :
    θ ∈ invertTests reject ω ↔ ω ∉ reject θ :=
  Iff.rfl

/-- The event of noncoverage of a parameter is its rejection region. -/
@[simp]
theorem noncoverageEvent_invertTests (reject : Θ → Set Ω) (θ : Θ) :
    {ω | θ ∉ invertTests reject ω} = reject θ := by
  ext ω
  change (¬ ω ∉ reject θ) ↔ ω ∈ reject θ
  exact Classical.not_not

variable [MeasurableSpace Ω] {reject : Θ → Set Ω} {θ : Θ}

/-- Measurability of the rejection region gives measurability of the coverage event. -/
theorem measurableSet_coverageEvent_invertTests (h : MeasurableSet (reject θ)) :
    MeasurableSet {ω | θ ∈ invertTests reject ω} :=
  h.compl

/-- For any law, the noncoverage probability equals the rejection probability. -/
theorem measure_noncoverage_invertTests (μ : Measure Ω) (reject : Θ → Set Ω) (θ : Θ) :
    μ {ω | θ ∉ invertTests reject ω} = μ (reject θ) := by
  rw [noncoverageEvent_invertTests]

/-- For a probability law, coverage is one minus the rejection probability. -/
theorem measureReal_coverage_invertTests (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : MeasurableSet (reject θ)) :
    μ.real {ω | θ ∈ invertTests reject ω} = 1 - μ.real (reject θ) :=
  probReal_compl_eq_one_sub h

/-- A level bound implies the corresponding coverage bound under the law in question. -/
theorem coverage_invertTests_of_size (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : MeasurableSet (reject θ)) {α : ℝ} (hsize : μ.real (reject θ) ≤ α) :
    1 - α ≤ μ.real {ω | θ ∈ invertTests reject ω} := by
  rw [measureReal_coverage_invertTests μ h]
  exact sub_le_sub_left hsize 1

/-- A common level bound over an indexed family of null laws implies uniform coverage.
The index can distinguish laws with the same true parameter. -/
theorem uniformCoverage_invertTests_of_size (laws : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (laws i)] (trueParameter : ι → Θ)
    (hmeas : ∀ i, MeasurableSet (reject (trueParameter i))) {α : ℝ}
    (hsize : ∀ i, (laws i).real (reject (trueParameter i)) ≤ α) :
    ∀ i, 1 - α ≤ (laws i).real {ω | trueParameter i ∈ invertTests reject ω} :=
  fun i => coverage_invertTests_of_size (laws i) (hmeas i) (hsize i)

end Econometrics.Statistics
