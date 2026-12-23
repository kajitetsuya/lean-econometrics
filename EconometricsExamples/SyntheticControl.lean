module

import Econometrics.Causal.SyntheticControl
import Mathlib.Tactic.NormNum

open Econometrics.Causal.SyntheticControl
open scoped BigOperators

namespace Econometrics.Causal.Examples.Synthetic

private noncomputable def half : DonorWeights Bool where
  weight _ := 1/2
  nonneg := by intro; norm_num
  normalized := by norm_num [Fintype.sum_bool]

private def low : DonorWeights Bool where
  weight j := if j then 0 else 1
  nonneg := by intro j; cases j <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]

private def panel : FactorModel Bool Unit Bool Bool where
  common t := if t then 7 else 3
  predictor _ _ := 1
  loading u k := if k then (if u = none then 5 else 0) else
    match u with
    | none => 2
    | some false => 1
    | some true => 3
  predictorCoefficient _ _ := 2
  factor t k := if k then 0 else if t then 3 else 1
  shock _ _ := 0

private theorem span : panel.PreSpan ({false} : Finset Bool) (fun _ => 3) true := by
  intro k
  cases k <;> norm_num [panel]

/-- A synthetic control whose pre-treatment balance identifies its untreated
outcome in the post period. -/
example : panel.predictionError half true = 0 := by
  apply panel.exact_recovery half span
  · intro x
    exact half.gap_const 1
  · intro t ht
    have h : t = false := Finset.mem_singleton.mp ht
    subst t
    norm_num [FactorModel.predictionError,FactorModel.untreated,DonorWeights.gap,
      DonorWeights.synthetic,half,panel,Fintype.sum_bool]
  · intro _ _
    exact half.gap_const 0
  · exact half.gap_const 0

/-- Using only the low donor leaves a pre-period discrepancy of one.
With a factor loading three times as large after treatment, the error is
exactly the bound of three. -/
example : panel.predictionError low false = 1 ∧ |panel.predictionError low true| ≤ 3 := by
  constructor
  · norm_num [FactorModel.predictionError,FactorModel.untreated,DonorWeights.gap,
      DonorWeights.synthetic,low,panel,Fintype.sum_bool]
  · have h := panel.abs_predictionError_le low span
    refine h.trans_eq ?_
    norm_num [FactorModel.predictorGap,FactorModel.shockGap,FactorModel.predictionError,
      FactorModel.untreated,DonorWeights.gap,DonorWeights.synthetic,
      low,panel,Fintype.sum_bool]

private def missingDirection : FactorModel Bool Unit Bool Bool :=
  { panel with factor := fun t k => if k = t then 1 else 0 }

/-- A direction that is invisible before treatment can leave a nonzero
post-period error despite exact pre-treatment fit. -/
example : missingDirection.predictionError half false = 0 ∧
    missingDirection.predictionError half true = 5 ∧
    ¬ (∃ coeff, missingDirection.PreSpan {false} coeff true) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [FactorModel.predictionError,FactorModel.untreated,DonorWeights.gap,
      DonorWeights.synthetic,half,missingDirection,panel,Fintype.sum_bool]
  · norm_num [FactorModel.predictionError,FactorModel.untreated,DonorWeights.gap,
      DonorWeights.synthetic,half,missingDirection,panel,Fintype.sum_bool]
  · rintro ⟨coeff,h⟩
    have h' := h true
    norm_num [missingDirection,panel] at h'

end Econometrics.Causal.Examples.Synthetic
