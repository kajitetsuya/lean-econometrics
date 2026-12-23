module

import Econometrics.Statistics.Sampling.ProductExperiment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal BigOperators

namespace Econometrics.Examples

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable def threeQuarters : I := ⟨3 / 4, by constructor <;> norm_num⟩

private noncomputable def alternative : Fin 2 → I := fun i ↦ if i = 0 then quarter else threeQuarters

private noncomputable def sharedDraw : Experiment Unit Bool (Bool × Bool) where
  law _ := bernoulliMeasure true false half
  probability _ := inferInstance
  observe b := (b, b)
  measurable_observe := measurable_of_finite _

/-- A duplicated Bernoulli record gives zero probability to discordant outcomes. -/
example : sharedDraw.observedLaw () {z | z.1 ≠ z.2} = 0 := by
  rw [sharedDraw.observedLaw_apply () (Set.toFinite _).measurableSet]
  simp [sharedDraw]

example : sharedDraw.observedLaw () ≠
    (bernoulliMeasure true false half).prod (bernoulliMeasure true false half) := by
  intro h
  let A := ({true} : Set Bool) ×ˢ ({false} : Set Bool)
  have hA : MeasurableSet A := (measurableSet_singleton true).prod (measurableSet_singleton false)
  have hzero : (sharedDraw.observedLaw ()).real A = 0 := by
    rw [measureReal_def, sharedDraw.observedLaw_apply () hA]
    have he : sharedDraw.observe ⁻¹' A = ∅ := by
      ext b
      cases b <;> simp [A, sharedDraw]
    rw [he, measure_empty, ENNReal.toReal_zero]
  have hprod : ((bernoulliMeasure true false half).prod (bernoulliMeasure true false half)).real A =
      1 / 4 := by
    unfold A
    rw [measureReal_prod_prod,
      bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton true)
        (by simp) (by simp),
      bernoulliMeasure_real_apply_of_notMem_of_mem half (measurableSet_singleton false)
        (by simp) (by simp)]
    change (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4
    norm_num
  rw [h, hprod] at hzero
  norm_num at hzero

/-- The heterogeneous odds of two successes give a likelihood ratio of three quarters. -/
example : (∏ i, bernoulliDensityRatio (alternative i) half true).toReal = (3 : ℝ) / 4 := by
  rw [ENNReal.toReal_prod, Fin.prod_univ_two]
  norm_num [bernoulliDensityRatio, alternative, half, quarter, threeQuarters,
    ENNReal.toReal_div, ENNReal.coe_toReal, unitInterval.toNNReal]
  change ((1 : ℝ) / 4) / (1 / 2) * (((3 : ℝ) / 4) / (1 / 2)) = 3 / 4
  norm_num

example :
    ∀ᵐ z ∂(Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false half)),
      llr (Measure.pi (fun i ↦ bernoulliMeasure true false (alternative i)))
        (Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false half)) z =
          Real.log (∏ i, bernoulliDensityRatio (alternative i) half (z i)).toReal := by
  have h0 : toNNReal half ≠ 0 := by
    intro hz
    have h := congrArg (fun r : NNReal ↦ (r : ℝ)) hz
    change (1 : ℝ) / 2 = 0 at h
    norm_num at h
  have h1 : toNNReal (σ half) ≠ 0 := by
    intro hz
    have h := congrArg (fun r : NNReal ↦ (r : ℝ)) hz
    change 1 - (1 : ℝ) / 2 = 0 at h
    norm_num at h
  have hmeas (i : Fin 2) : Measurable (bernoulliDensityRatio (alternative i) half) :=
    measurable_of_finite _
  have hcoord :
      (fun i ↦ (bernoulliMeasure true false half).withDensity
        (bernoulliDensityRatio (alternative i) half)) =
        fun i ↦ bernoulliMeasure true false (alternative i) :=
    funext fun i ↦ bernoulliMeasure_withDensity_ratio (alternative i) half h0 h1
  have (i : Fin 2) : IsFiniteMeasure
      ((bernoulliMeasure true false half).withDensity (bernoulliDensityRatio (alternative i) half)) := by
    rw [congrFun hcoord i]
    infer_instance
  have hp := (congrArg Measure.pi hcoord).symm.trans
    (pi_withDensity_eq (fun _ ↦ bernoulliMeasure true false half) _ hmeas)
  rw [hp]
  have hprod : Measurable (fun z : Fin 2 → Bool ↦ ∏ i,
      bernoulliDensityRatio (alternative i) half (z i)) :=
    Finset.measurable_prod Finset.univ (fun i _ ↦ (hmeas i).comp (measurable_pi_apply i))
  filter_upwards [Measure.rnDeriv_withDensity _ hprod] with z hz
  rw [llr, hz]

end Econometrics.Examples
