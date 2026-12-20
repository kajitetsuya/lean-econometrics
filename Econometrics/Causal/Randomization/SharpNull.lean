module

public import Econometrics.Statistics.Testing.FiniteRandomization
public import Econometrics.Statistics.Testing.Inversion

/-!
# Inference for a sharp constant assignment effect

An outcome under assignment z is a fixed control response plus the assigned effect.
Imputation subtracts a candidate effect from the outcomes observed in the treated arm.
-/

@[expose] public section

open MeasureTheory

namespace Econometrics.Causal

variable {I : Type*}

/-- The fixed response schedule under a constant additive assignment effect. -/
def additiveAssignmentOutcome (control : I → ℝ) (τ : ℝ) (z : I → Bool) (i : I) : ℝ :=
  control i + if z i then τ else 0

/-- Control outcomes imputed from one realized assignment and its outcomes. -/
def imputeControl (z : I → Bool) (outcome : I → ℝ) (τ : ℝ) (i : I) : ℝ :=
  outcome i - if z i then τ else 0

/-- Imputation at the true effect recovers every control outcome. -/
theorem imputeControl_additiveAssignmentOutcome (control : I → ℝ) (τ : ℝ) (z : I → Bool) :
    imputeControl z (additiveAssignmentOutcome control τ z) τ = control := by
  funext i
  simp [imputeControl, additiveAssignmentOutcome]

variable [MeasurableSpace (I → Bool)]

/-- A sharp-null randomization p-value computed from observed outcomes. -/
noncomputable def sharpNullPValue (μ : Measure (I → Bool))
    (statistic : (I → Bool) → (I → ℝ) → ℝ) (τ : ℝ)
    (z : I → Bool) (outcome : I → ℝ) : ℝ :=
  Statistics.randomizationPValue μ
    (fun w => statistic w (additiveAssignmentOutcome (imputeControl z outcome τ) τ w)) z

/-- Under the sharp null the reconstructed reference statistic uses the fixed true schedule. -/
theorem sharpNullPValue_additiveAssignmentOutcome (μ : Measure (I → Bool))
    (statistic : (I → Bool) → (I → ℝ) → ℝ) (control : I → ℝ) (τ : ℝ) (z : I → Bool) :
    sharpNullPValue μ statistic τ z (additiveAssignmentOutcome control τ z) =
      Statistics.randomizationPValue μ (fun w => statistic w (additiveAssignmentOutcome control τ w)) z := by
  simp [sharpNullPValue, imputeControl_additiveAssignmentOutcome]

/-- The confidence set retains candidate effects with p-values strictly above the level. -/
noncomputable def sharpNullConfidenceSet (μ : Measure (I → Bool))
    (statistic : (I → Bool) → (I → ℝ) → ℝ) (α : ℝ)
    (z : I → Bool) (outcome : I → ℝ) : Set ℝ :=
  Statistics.invertTests (fun τ => {p : (I → Bool) × (I → ℝ) |
    sharpNullPValue μ statistic τ p.1 p.2 ≤ α}) (z, outcome)

/-- Inverting the sharp-null tests covers the true constant effect over the assignment law. -/
theorem coverage_sharpNullConfidenceSet [Finite I] (μ : Measure (I → Bool))
    [IsProbabilityMeasure μ] (statistic : (I → Bool) → (I → ℝ) → ℝ)
    (control : I → ℝ) (τ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hmeas : MeasurableSet {z | sharpNullPValue μ statistic τ z
      (additiveAssignmentOutcome control τ z) ≤ α}) :
    1 - α ≤ μ.real {z | τ ∈ sharpNullConfidenceSet μ statistic α z
      (additiveAssignmentOutcome control τ z)} := by
  let reject : ℝ → Set (I → Bool) := fun t =>
    {z | sharpNullPValue μ statistic t z (additiveAssignmentOutcome control τ z) ≤ α}
  have hsize : μ.real (reject τ) ≤ α := by
    simpa [reject, sharpNullPValue_additiveAssignmentOutcome] using
      Statistics.measureReal_randomizationPValue_le μ
        (fun w => statistic w (additiveAssignmentOutcome control τ w)) hα
  exact Statistics.coverage_invertTests_of_size μ hmeas hsize

end Econometrics.Causal
