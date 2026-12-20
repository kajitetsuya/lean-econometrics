module

import Econometrics.Inference.LogitEfficientScore
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
open Econometrics.Inference.BinaryLogit Econometrics.Statistics

namespace EfficientSlopeClient

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → Record}

/-- The intercept adjustment is zero in the symmetric benchmark. -/
example : ⟪interceptScoreLp, slopeScoreLp⟫ / ‖interceptScoreLp‖ ^ 2 = 0 := by
  rw [interceptSlopeScore_inner, zero_div]

example (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hm : ∀ i, Measurable (Z i)) :
    TendstoInDistribution (fun (n : ℕ) z ↦ Real.sqrt n * (fit 1 Z n z).2)
      atTop id (fun _ ↦ μ)
      (gaussianReal 0 ((‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹).toNNReal) :=
  fittedSlope_efficientLimit (by norm_num) hi hLaw hm

example : (‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹ = 4 :=
  inverse_efficientSlopeInformation

example (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hm : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ (fun (n : ℕ) z ↦ Real.sqrt n * (fit 1 Z n z).2 -
      normalizedScore Z (fun x ↦ 4 * efficientScore interceptTangent slopeScoreLp x) n z)
      atTop (fun _ ↦ 0) := by
  simpa only [inverse_efficientSlopeInformation] using
    fittedSlope_efficientRepresentation (K := 1) (by norm_num) hi hLaw hm

end EfficientSlopeClient
