module

import Econometrics.Causal.DistributionalEffects
import Mathlib.Tactic.NormNum

/-! # A population with the same two marginals and different winner shares -/

open Econometrics.Causal Econometrics.Identification MeasureTheory Set
noncomputable section
namespace Econometrics.Examples.DistributionalEffects

private def fair : Measure Bool :=
  lawMix (Measure.dirac false) (Measure.dirac true) (1/2)

private theorem fair_mass (s : Set Bool) :
    fair.real s = (1-1/2)*(Measure.dirac false).real s +
      1/2*(Measure.dirac true).real s :=
  lawMix_real _ _ _ (by norm_num) (by norm_num)

private instance : IsProbabilityMeasure fair := by
  constructor
  rw [fair, lawMix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel, ENNReal.ofReal_one]

private def y (b : Bool) : ℝ := if b then 1 else 0
private def flipY (b : Bool) : ℝ := y (!b)

private theorem same_law : potentialOutcomeLaw fair flipY = potentialOutcomeLaw fair y := by
  have hf : Measurable flipY := measurable_of_finite _
  have hy : Measurable y := measurable_of_finite _
  have he : (1 : ℝ) - 1/2 = 1/2 := by norm_num
  simp only [potentialOutcomeLaw, fair, lawMix, he, Measure.map_add _ _ hf,
    Measure.map_add _ _ hy, Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hy.aemeasurable,
    Measure.map_dirac]
  rw [add_comm]
  rfl

private theorem whole : MeasurableSet (univ : Set Bool) ∧ 0 < fair.real univ :=
  ⟨MeasurableSet.univ, measureReal_univ_pos⟩

private def winners (f : Bool → ℝ) := probabilityOfBenefitOn fair y f univ whole

private theorem shares : winners y = 0 ∧ winners flipY = 1/2 := by
  have h : {b | y b < flipY b} = {false} := by
    ext b
    cases b <;> norm_num [flipY, y]
  simp only [winners, probabilityOfBenefitOn, univ_inter, h]
  simp only [fair_mass]
  norm_num [measureReal_def, Measure.dirac_apply]

/-- The baseline law is fixed and observing the treated marginal does not identify
the population share of strict beneficiaries. -/
theorem benefit_not_identified :
    ¬ PointIdentified (fun f : Bool → ℝ => Measurable f)
      (potentialOutcomeLaw fair) winners (potentialOutcomeLaw fair y) := by
  apply not_pointIdentified_of_ne y flipY (measurable_of_finite _) rfl
    (measurable_of_finite _) same_law
  norm_num [shares.1, shares.2]

#print axioms benefit_not_identified
#print axioms potentialOutcomeCDF_eq
#print axioms jointPotentialOutcomeLaw_mem
#print axioms PotentialOutcomes.assignment_law_eq_joint
#print axioms treatmentEffectLaw_eq_map_joint
#print axioms treatmentEffectFunctional_eq_integral
#print axioms benefit_harm_noEffect
#print axioms conditional_gain_probability
#print axioms benefit_eq_conditional_gain
#print axioms harm_eq_conditional_gain
#print axioms average_eq_conditional_gain
#print axioms average_univ_eq_marginal_means

end Econometrics.Examples.DistributionalEffects
