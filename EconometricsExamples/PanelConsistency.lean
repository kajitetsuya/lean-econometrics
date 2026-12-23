module

import Econometrics.Estimation.PanelConsistency
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Consistency with dependence within a two-date panel

Each unit draws one fair sign. Its two errors have opposite values, so independent
sampling operates at the unit level. The fixed effect is one and the slope is two.
-/

open MeasureTheory ProbabilityTheory Filter
open Econometrics.Estimation.PanelWithin
open scoped Matrix BigOperators Topology

namespace Econometrics.Examples.PanelConsistency

private def X (_ : Bool) (t : Fin 2) (_ : Fin 1) : ℝ := if t = 0 then -1 else 1
private def signValue (s : Bool) : ℝ := if s then 1 else -1
private def E (s : Bool) (t : Fin 2) : ℝ := signValue s * X s t 0
private def Y (s : Bool) (t : Fin 2) : ℝ := 1 + 2 * X s t 0 + E s t

private noncomputable def conditional : ConditionalPanel Unit Bool (Fin 2) (Fin 1) where
  mass _ _ := 1 / 2
  mass_nonneg _ _ := by norm_num
  mass_sum := by norm_num [Fintype.sum_bool]
  regressor _ := X false
  effect _ := 1
  history_injective := fun _ _ _ => Subsingleton.elim _ _
  error _ := E

private theorem exogenous : conditional.StrictExogenous := by
  intro h t
  fin_cases t <;> norm_num [conditional, E, X, signValue, Fintype.sum_bool]

private theorem population_score_zero :
    (∑ s : Bool, (1 / 2 : ℝ) * historyCross X E s 0) = 0 := by
  have h := conditional.weighted_within_moment exogenous (fun _ _ => 1) 0
  simp only [Fintype.sum_unique, one_mul, conditional] at h
  change (∑ t, ∑ s : Bool, (1 / 2 : ℝ) * within (fun u => X s u 0) t * within (E s) t) = 0 at h
  rw [Finset.sum_comm] at h
  simp_rw [mul_assoc, ← Finset.mul_sum] at h
  simpa only [historyCross, Finset.mul_sum] using h

private theorem gram_entry (s : Bool) : historyGram X s 0 0 = 2 := by
  norm_num [historyGram, X, within, timeMean, Fin.sum_univ_two]

private theorem cross_entry (s : Bool) : historyCross X Y s 0 = 4 + historyCross X E s 0 := by
  cases s <;> norm_num [historyCross, X, Y, E, signValue, within, timeMean, Fin.sum_univ_two]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : ℕ → Ω → Bool) (hindep : iIndepFun B μ)
    (hident : ∀ i, IdentDistrib (B i) (B 0) μ μ)
    (hLaw : HasLaw (B 0) (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) μ) :
    ∀ᵐ ω ∂μ,
      (∀ᶠ n in atTop, (sampleWithinGram X B n ω).det ≠ 0) ∧
      Tendsto (fun n => withinCoefficient X Y B n ω) atTop (𝓝 (fun _ => 2)) := by
  have hint (f : Bool → ℝ) : Integrable (fun ω => f (B 0 ω)) μ :=
    hLaw.integrable_comp (integrable_bernoulliMeasure _ _ _ f)
  have hErr : (∫ ω, historyCross X E (B 0 ω) 0 ∂μ) = 0 := by
    have h := hLaw.integral_comp (f := fun s => historyCross X E s 0)
      (measurable_of_finite _).aestronglyMeasurable
    norm_num [Function.comp_def, integral_bernoulliMeasure] at h
    have hz := population_score_zero
    norm_num [Fintype.sum_bool] at hz
    linarith only [h, hz]
  have hGram : populationWithinGram X B μ 0 0 = 2 := by
    simp [populationWithinGram, gram_entry]
  have hCross : populationWithinCross X Y B μ 0 = 4 := by
    unfold populationWithinCross
    simp only [cross_entry]
    rw [integral_add (integrable_const _) (hint fun s => historyCross X E s 0), hErr]
    simp
  apply withinCoefficient_tendsto_ae X Y B hindep hident (fun _ _ => measurable_of_finite _)
    (fun _ => measurable_of_finite _) (fun j k => hint fun s => historyGram X s j k)
    (fun j => hint fun s => historyCross X Y s j)
  · rw [Matrix.det_fin_one, hGram]
    norm_num
  · funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    norm_num [Matrix.mulVec, dotProduct, hGram, hCross]

end Econometrics.Examples.PanelConsistency
