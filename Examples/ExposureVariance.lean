module

import Econometrics.Causal.Randomization.ExposureContrastVariance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Signed exposure variance with and without joint exposure
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Econometrics.Causal.Examples

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : MeasurableSpace (Unit → Bool) := ⊤

private def onePopulation : {s : Finset Unit // s.Nonempty} :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

private instance : Unique ↥onePopulation.val where
  default := ⟨(), by simp [onePopulation]⟩
  uniq i := Subtype.ext (Subsingleton.elim _ _)

private def oneAssignment (arm : Bool) (_ : Unit) := arm

private def oneLaw : Measure (Unit → Bool) :=
  bernoulliMeasure (oneAssignment false) (oneAssignment true) ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure oneLaw := by
  unfold oneLaw
  infer_instance

private theorem oneLaw_real_apply (s : Set (Unit → Bool)) :
    oneLaw.real s = if oneAssignment false ∈ s then
      (if oneAssignment true ∈ s then 1 else 1 / 2) else
      (if oneAssignment true ∈ s then 1 / 2 else 0) := by
  rw [oneLaw, bernoulliMeasure_real_apply _ MeasurableSpace.measurableSet_top]
  norm_num

private theorem onePositive (i : ExposureContrastIndex onePopulation) :
    0 < oneLaw.real (exposureEvent (fun z j => z j) (id i.1) i.2) := by
  rcases i with ⟨a, i⟩
  cases a <;> norm_num [oneLaw_real_apply, oneAssignment, exposureEvent]

private def oneDesign : ExposureVariance.Design (ExposureContrastIndex onePopulation) (Unit → Bool) :=
  exposureContrastDesign onePopulation oneLaw (fun z i => z i) id
    (fun _ => MeasurableSpace.measurableSet_top) onePositive

private theorem oneMarginal (i : ExposureContrastIndex onePopulation) :
    oneDesign.marginal i = 1 / 2 := by
  rcases i with ⟨a, i⟩
  cases a <;>
    norm_num [ExposureVariance.Design.marginal, oneDesign, exposureContrastDesign, oneLaw_real_apply,
      oneAssignment, exposureEvent]

private theorem onePair (i j : ExposureContrastIndex onePopulation) :
    oneDesign.pair i j = if i.1 = j.1 then 1 / 2 else 0 := by
  rcases i with ⟨a, i⟩
  rcases j with ⟨b, j⟩
  cases a <;> cases b <;>
    norm_num [ExposureVariance.Design.pair, oneDesign, exposureContrastDesign, oneLaw_real_apply,
      oneAssignment, exposureEvent]

private def oneOutcome (arm : Bool) (_ : Unit) : ℝ := if arm then 2 else 1

private def oneResponse : PotentialOutcomes Unit Bool Unit Unit ℝ where
  treatmentUnderAssignment _ _ _ := ()
  outcomeUnderAssignmentTreatment z _ _ i := oneOutcome (z i) i

private def oneMark := signedExposureMark onePopulation oneOutcome

private def oneObservedMark (z : Unit → Bool) :=
  signedExposureMark onePopulation (fun _ => oneResponse.outcomeUnderAssignment z ())

private theorem oneMark_cases (i : ExposureContrastIndex onePopulation) :
    oneMark i = if i.1 then 2 else -1 := by
  rcases i with ⟨a, i⟩
  cases a <;> norm_num [oneMark, signedExposureMark, onePopulation, oneOutcome]

private theorem oneMark_agrees (i : ExposureContrastIndex onePopulation) (z : Unit → Bool)
    (selected : z ∈ oneDesign.selected i) : oneObservedMark z i = oneMark i := by
  change z i.2 = i.1 at selected
  simp only [oneMark, oneObservedMark, signedExposureMark, oneResponse, PotentialOutcomes.outcomeUnderAssignment]
  rw [selected]

private theorem oneVariance :
    Var[horvitzThompsonExposureContrast onePopulation oneLaw (fun z i => z i) id
      (fun z => oneResponse.outcomeUnderAssignment z ()); oneLaw] = 9 := by
  rw [variance_horvitzThompsonExposureContrast onePopulation oneLaw (fun z i => z i)
    id (fun _ => MeasurableSpace.measurableSet_top) onePositive oneResponse () oneOutcome (fun _ _ => rfl)]
  change oneDesign.designVariance oneMark = 9
  norm_num [ExposureVariance.Design.designVariance, ExposureVariance.Design.varianceTerm,
    Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_unique, oneMarginal, onePair, oneMark_cases]

private theorem oneNaive :
    (∫ z, oneDesign.pairVarianceEstimate oneObservedMark z ∂oneLaw) = 5 := by
  change (∫ z, oneDesign.pairVarianceEstimate oneObservedMark z ∂oneDesign.law) = 5
  rw [oneDesign.integral_pairVarianceEstimate oneObservedMark oneMark oneMark_agrees]
  norm_num [ExposureVariance.Design.varianceTerm, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_unique, oneMarginal, onePair, oneMark_cases]

/-- The two arms never occur together. The observable positive-pair estimate has mean five,
the Young-corrected estimate has mean ten, and the design variance is nine. -/
example :
    Var[horvitzThompsonExposureContrast onePopulation oneLaw (fun z i => z i) id
      (fun z => oneResponse.outcomeUnderAssignment z ()); oneLaw] = 9 ∧
    (∫ z, oneDesign.pairVarianceEstimate oneObservedMark z ∂oneLaw) = 5 ∧
    (∫ z, oneDesign.conservativeVarianceEstimate oneObservedMark z ∂oneLaw) = 10 := by
  refine ⟨oneVariance, oneNaive, ?_⟩
  change (∫ z, oneDesign.conservativeVarianceEstimate oneObservedMark z ∂oneDesign.law) = 10
  rw [oneDesign.integral_conservativeVarianceEstimate oneObservedMark oneMark oneMark_agrees]
  norm_num [ExposureVariance.Design.varianceTerm, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_unique, oneMarginal, onePair, oneMark_cases]

private def fairCoin : Measure Bool := bernoulliMeasure false true ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

private theorem fairCoin_true : fairCoin.real {true} = 1 / 2 := by
  rw [fairCoin, bernoulliMeasure_real_apply _ MeasurableSpace.measurableSet_top]
  norm_num

private theorem fairCoin_full : fairCoin.real {false, true} = 1 := by
  have full : ({false, true} : Set Bool) = Set.univ := by
    ext b
    cases b <;> simp
  rw [full, probReal_univ]

private theorem fairCoin_prod_true : (fairCoin.prod fairCoin).real {(true, true)} = 1 / 4 := by
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, fairCoin_true]
  norm_num

private def independentSelected (i : Bool) : Set (Bool × Bool) :=
  if i then Set.univ ×ˢ {true} else {true} ×ˢ Set.univ

private def independentDesign : ExposureVariance.Design Bool (Bool × Bool) where
  law := fairCoin.prod fairCoin
  isProbability := inferInstance
  selected := independentSelected
  measurable_selected i := by
    cases i <;> simp [independentSelected, MeasurableSet.prod]
  marginal_pos i := by
    cases i <;> norm_num [independentSelected, measureReal_prod_prod, fairCoin_true, fairCoin_full]

private theorem independentMarginal (i : Bool) : independentDesign.marginal i = 1 / 2 := by
  cases i <;>
    norm_num [ExposureVariance.Design.marginal, independentDesign, independentSelected, measureReal_prod_prod,
      fairCoin_true, fairCoin_full]

private theorem independentPair (i j : Bool) :
    independentDesign.pair i j = if i = j then 1 / 2 else 1 / 4 := by
  cases i <;> cases j <;>
    norm_num [ExposureVariance.Design.pair, independentDesign, independentSelected, Set.prod_inter_prod,
      measureReal_prod_prod, fairCoin_true, fairCoin_full, fairCoin_prod_true]

private def independentMark (i : Bool) : ℝ := if i then 2 else -1

/-- The independent inclusions have strictly positive pair probabilities, and the exact
joint-inclusion estimator is unbiased for design variance five. -/
example :
    (∫ z, independentDesign.pairVarianceEstimate (fun _ => independentMark) z ∂independentDesign.law) = 5 ∧
    Var[independentDesign.htSum independentMark; independentDesign.law] = 5 := by
  have hPairs (i j : Bool) : 0 < independentDesign.pair i j := by
    cases i <;> cases j <;> norm_num [independentPair, independentMarginal]
  have variance : Var[independentDesign.htSum independentMark; independentDesign.law] = 5 := by
    rw [independentDesign.variance_htSum]
    norm_num [ExposureVariance.Design.designVariance, ExposureVariance.Design.varianceTerm,
      Fintype.sum_bool, independentMarginal,
      independentPair, independentMark]
  exact ⟨(independentDesign.integral_pairVarianceEstimate_eq_variance _ independentMark
    (fun _ _ _ => rfl) hPairs).trans variance, variance⟩

end

end Econometrics.Causal.Examples
