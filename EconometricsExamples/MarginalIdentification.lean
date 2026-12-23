module

import Econometrics.Causal.AdjustedMarginals
import Econometrics.Causal.BinaryTrial

/-! # Missing support can destroy identification under randomization -/

open MeasureTheory ProbabilityTheory Set Econometrics.Identification Econometrics.Causal
noncomputable section
namespace Econometrics.Examples.MarginalIdentification

/-- Treatment is always false. The observed outcome is always false as well.
The unobserved treated response is the state itself. -/
private def compatible (μ : Measure Bool) :=
  IsProbabilityMeasure μ ∧
    ConsistentInArm μ (fun _ => false) true (fun _ => false) id ∧
    IndepFun (fun _ => false) id μ

private theorem possible (b : Bool) : compatible (Measure.dirac b) := by
  refine ⟨inferInstance, Filter.Eventually.of_forall ?_, indepFun_const_left _ _⟩
  simp

theorem unsupported :
    ¬ PointIdentified compatible (fun μ => μ.map fun _ => (false, false))
      (fun μ => potentialOutcomeLaw μ id) (Measure.dirac (false, false)) := by
  have obs (b : Bool) : (Measure.dirac b).map (fun _ => (false, false)) =
      Measure.dirac (false, false) := by rw [Measure.map_dirac]
  refine not_pointIdentified_of_ne (Measure.dirac false) (Measure.dirac true)
    (possible false) (obs false) (possible true) (obs true) ?_
  intro h
  have e := congrArg (fun ν : Measure Bool => ν {true}) h
  simp [potentialOutcomeLaw] at e

/-- If treatment equals the covariate, the target design includes an unsupported
covariate-treatment cell whenever the opposite group has positive mass. -/
theorem diagonal_no_overlap (μ : Measure Bool) (h : μ {false} ≠ 0) :
    ¬ setArm (μ.map (fun b => (b,b))) true ≪ μ.map (fun b => (b,b)) := by
  intro hac
  have md : Measurable (fun b : Bool => (b,b)) := measurable_id.prodMk measurable_id
  have ma : Measurable (fun z : Bool × Bool => (z.1,true)) := measurable_fst.prodMk measurable_const
  have hz : μ.map (fun b => (b,b)) {(false,true)} = 0 := by
    rw [Measure.map_apply md (measurableSet_singleton _)]
    have e : (fun b : Bool => (b,b)) ⁻¹' {(false,true)} = ∅ := by
      ext b
      cases b <;> simp
    rw [e, measure_empty]
  have he := hac hz
  rw [setArm, Measure.map_map ma
    md, Measure.map_apply (by fun_prop)
    (measurableSet_singleton _)] at he
  have he' : ((fun z : Bool × Bool => (z.1,true)) ∘ (fun b => (b,b))) ⁻¹' {(false,true)} =
      {false} := by ext b; cases b <;> simp
  exact h (he' ▸ he)

#print axioms randomized_marginal
#print axioms pointIdentified_randomized
#print axioms BinaryTrial.identifiedSet_eq_couplings
#print axioms standardized_marginal
#print axioms adjusted_marginal_event
#print axioms pointIdentified_adjusted
#print axioms unsupported
#print axioms diagonal_no_overlap

end Econometrics.Examples.MarginalIdentification
