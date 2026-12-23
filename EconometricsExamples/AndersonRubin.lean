module

import Econometrics.Inference.AndersonRubin

/-!
# Exact Anderson–Rubin coverage in a small fixed design
-/

open MeasureTheory ProbabilityTheory Econometrics.Statistics
open Econometrics.Inference.AndersonRubin

namespace Econometrics.Inference.Examples

private abbrev SmallCoordinate := CoordinateIndex (Fin 1) 0 1
private abbrev SmallSample := EuclideanSpace ℝ SmallCoordinate

private noncomputable def smallDesign : Design (Fin 1) 0 1 SmallSample :=
  EuclideanSpace.basisFun SmallCoordinate ℝ

/-- The fixed design has one included regressor, one residualized excluded instrument, and
two residual degrees of freedom. -/
example : Module.finrank ℝ (blockSpan smallDesign includedIndex) = 1 ∧
    Module.finrank ℝ (blockSpan smallDesign instrumentIndex) = 1 ∧
    Module.finrank ℝ (blockSpan smallDesign residualIndex) = 2 := by
  simp [finrank_blockSpan]

private def regressors (firstStage : Fin 1 → blockSpan smallDesign instrumentIndex)
    (error : SmallSample) (j : Fin 1) : SmallSample :=
  (firstStage j : SmallSample) + error

/-- A single F(1, 2) threshold gives exact coverage for all first-stage coefficients in the
instrument span, including zero. The regressor disturbance is the structural Gaussian error. -/
example {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (trueCoefficient : Fin 1 → ℝ)
    (includedEffect : blockSpan smallDesign includedIndex) (σ : ℝ) (hσ : 0 < σ) :
    ∃ c, (centralF 1 2).real (Set.Ioi c) = α ∧
      ∀ firstStage : Fin 1 → blockSpan smallDesign instrumentIndex,
        (stdGaussian SmallSample).real {ε |
          trueCoefficient ∈ confidenceSet smallDesign c
            (fun error => structuralResponse (regressors firstStage error) trueCoefficient
              includedEffect σ error) (regressors firstStage) ε} = 1 - α := by
  obtain ⟨c, hc⟩ := exists_centralF_criticalValue 0 1 hα₀ hα₁
  refine ⟨c, hc, fun firstStage => ?_⟩
  exact measureReal_coverage_under_null smallDesign hc (regressors firstStage) trueCoefficient
    includedEffect includedEffect.property σ hσ measurable_id HasLaw.id

end Econometrics.Inference.Examples
