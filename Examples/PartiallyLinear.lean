module

import Econometrics.Estimation.PartiallyLinear
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open Econometrics.Estimation.PartiallyLinear

namespace Econometrics.Estimation.Examples

private noncomputable def P : Measure Bool :=
  bernoulliMeasure true false ⟨1/2, by norm_num⟩

private instance : IsProbabilityMeasure P := by unfold P; infer_instance

private def v (b : Bool) : ℝ := if b then 1 else -1

private theorem numerator (t : ℝ) : pairing P v (fun _ => t) = 0 := by
  norm_num [pairing,P,v,integral_bernoulliMeasure]

/-- A nontrivial perturbation of both candidate regressions has quadratic score bias.
Its first derivative at the oracle is zero. -/
example :
    pairing P (v - (fun _ => 1)) ((fun _ => 0) - (fun _ => 3) + (2 : ℝ) • (fun _ => 1)) = 1 ∧
      HasDerivAt (fun t : ℝ => pairing P (v - t • (fun _ => 1))
        ((fun _ => 0) - t • (fun _ => 3) + (2 : ℝ) • (t • (fun _ => 1)))) 0 0 := by
  have hP (f : Bool → ℝ) : MemLp f 2 P :=
    MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (max ‖f false‖ ‖f true‖)
      (Filter.Eventually.of_forall fun x => by cases x; exacts [le_max_left _ _, le_max_right _ _])
  have ho (c d : ℝ) : pairing P (fun _ => c) (fun _ => d) = c * d := by
    simp [pairing,P]
  have h := bias_eq P v (fun _ => 0) (fun _ => 3) (fun _ => 1) 2
    (hP _) (hP _) (hP _) (hP _) (numerator 0) (numerator 3) (numerator 1) (by simp [ho])
  refine ⟨by norm_num [ho] at h ⊢; exact h, ?_⟩
  exact bias_path_deriv_zero P v (fun _ => 0) (fun _ => 3) (fun _ => 1) 2
    (hP _) (hP _) (hP _) (hP _) (numerator 0) (numerator 3) (numerator 1) (by simp [ho])

end Econometrics.Estimation.Examples
