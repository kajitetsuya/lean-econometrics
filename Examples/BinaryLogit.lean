module

import Econometrics.Inference.BinaryLogit
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory
open Econometrics.Inference.BinaryLogit
open Econometrics.Estimation.BinaryLogit
open scoped Topology

namespace Econometrics.Examples

/-- With a constant regressor, intercept and slope cannot be separately identified. -/
example :
    ¬ Function.Injective (fun (θ : ℝ × ℝ) (_ : Unit) => logistic (θ.1 + θ.2)) := by
  intro h
  have hc := h (a₁ := ((0 : ℝ),1)) (a₂ := (1,0)) (by norm_num)
  have := congrArg Prod.fst hc
  norm_num at this

/-- The actual compact-domain logit fit delivers a feasible slope interval
from independent observations with uniform covariate and binary response cells. -/
private noncomputable def productLaw : Measure (ℕ → Record) :=
  Measure.infinitePi (fun _ : ℕ => benchmarkLaw)

private instance : IsProbabilityMeasure productLaw := by unfold productLaw; infer_instance

private def observe (i : ℕ) (ω : ℕ → Record) : Record := ω i

example :
    Tendsto (fun n => productLaw.real {ω | 0 ∈ slopeInterval 2 1.96 observe n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-1.96) 1.96))) := by
  have hm (i : ℕ) : Measurable (observe i) := measurable_pi_apply i
  have hi : iIndepFun observe productLaw := iIndepFun_infinitePi (P := fun _ : ℕ => benchmarkLaw)
    (X := fun _ : ℕ => (id : Record → Record)) (fun _ => measurable_id)
  have hl (i : ℕ) : HasLaw (observe i) benchmarkLaw productLaw :=
    ⟨(hm i).aemeasurable, (measurePreserving_eval_infinitePi (fun _ : ℕ => benchmarkLaw) i).map_eq⟩
  exact slopeInterval_coverage (by norm_num) hi hl hm (by norm_num)

end Econometrics.Examples
