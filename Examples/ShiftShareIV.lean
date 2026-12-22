module

import Econometrics.Estimation.ShiftShareIV
import Econometrics.Identification.ShockAssignment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted shift-share IV and correlated shock assignment
-/

open scoped BigOperators Matrix

namespace Econometrics.Estimation.Examples

open Econometrics.Identification

noncomputable section

private def weight (i : Fin 3) : ℝ := if i = 0 then 1 / 9 else 4 / 9

private def treatedShare (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 4 else if i = 1 then 1 / 2 else 3 / 4

private def shiftDesign : ShiftShareIV.Design (Fin 3) Bool where
  weight := weight
  weight_nonneg i := by fin_cases i <;> norm_num [weight]
  weight_sum := by norm_num [weight, Fin.sum_univ_succ]
  share i j := if j then treatedShare i else 1 - treatedShare i
  share_nonneg i j := by fin_cases i <;> cases j <;> norm_num [treatedShare]
  share_sum i := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

private def controls : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 1]
private def regressor : Fin 3 → ℝ := ![0, 1, 3]
private def response : Fin 3 → ℝ := ![2, 1, 5]
private def realizedShock (j : Bool) : ℝ := if j then 4 else 0
private def weightedIntercept : Matrix (Fin 3) (Fin 1) ℝ := !![1 / 3; 2 / 3; 2 / 3]
private def sqrtWeightMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 0, 0; 0, 2 / 3, 0; 0, 0, 2 / 3]

private theorem sqrtNine : Real.sqrt (9 : ℝ) = 3 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

private theorem sqrtFour : Real.sqrt (4 : ℝ) = 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

private theorem sqrt_weights : shiftDesign.sqrtWeights = sqrtWeightMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ShiftShareIV.Design.sqrtWeights, Matrix.diagonal_apply, sqrtWeightMatrix, shiftDesign,
      weight, sqrtNine, sqrtFour]

private theorem weighted_controls : shiftDesign.weightedControls controls = weightedIntercept := by
  rw [ShiftShareIV.Design.weightedControls, sqrt_weights]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sqrtWeightMatrix, controls, weightedIntercept, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem gram : weightedInterceptᵀ * weightedIntercept = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [weightedIntercept, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem rank_controls : Function.Injective (shiftDesign.weightedControls controls).mulVec := by
  rw [weighted_controls]
  intro a b h
  have rowZero := congrFun h 0
  have value : a 0 = b 0 := by
    apply mul_left_cancel₀ (show (1 / 3 : ℝ) ≠ 0 by norm_num)
    simpa [weightedIntercept, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using rowZero
  funext j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact value

private theorem has_intercept : ∃ a : Fin 1 → ℝ, controls *ᵥ a = fun _ => 1 := by
  refine ⟨fun _ => 1, ?_⟩
  funext i
  fin_cases i <;> norm_num [controls, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem residual_regressor : shiftDesign.residual controls regressor = ![-16 / 9, -7 / 9, 11 / 9] := by
  rw [ShiftShareIV.Design.residual, weighted_controls, sqrt_weights]
  simp only [leastSquares, gram, inv_one, Matrix.one_mulVec]
  funext i
  fin_cases i <;>
    norm_num [regressor, controls, sqrtWeightMatrix, weightedIntercept, Matrix.mulVec, Matrix.vecMul, Matrix.vecHead, Function.swap, dotProduct,
      Fin.sum_univ_succ]

private theorem residual_response : shiftDesign.residual controls response = ![-8 / 9, -17 / 9, 19 / 9] := by
  rw [ShiftShareIV.Design.residual, weighted_controls, sqrt_weights]
  simp only [leastSquares, gram, inv_one, Matrix.one_mulVec]
  funext i
  fin_cases i <;>
    norm_num [response, controls, sqrtWeightMatrix, weightedIntercept, Matrix.mulVec, Matrix.vecMul, Matrix.vecHead, Function.swap, dotProduct,
      Fin.sum_univ_succ]

private theorem firstStage : shiftDesign.unitMoment realizedShock (shiftDesign.residual controls regressor) =
    20 / 27 := by
  rw [residual_regressor]
  norm_num [ShiftShareIV.Design.unitMoment, ShiftShareIV.Design.instrument, shiftDesign, weight,
    treatedShare, realizedShock, Fin.sum_univ_succ, Fintype.sum_bool]

private theorem reducedForm : shiftDesign.unitMoment realizedShock (shiftDesign.residual controls response) =
    28 / 27 := by
  rw [residual_response]
  norm_num [ShiftShareIV.Design.unitMoment, ShiftShareIV.Design.instrument, shiftDesign, weight,
    treatedShare, realizedShock, Fin.sum_univ_succ, Fintype.sum_bool]

/-- With heterogeneous weights and shares, both IV regressions give seven fifths. -/
example :
    shiftDesign.unitIV controls realizedShock regressor response = 7 / 5 ∧
    shiftDesign.shockIV controls realizedShock regressor response = 7 / 5 := by
  have relevant : shiftDesign.unitMoment realizedShock (shiftDesign.residual controls regressor) ≠ 0 := by
    rw [firstStage]
    norm_num
  have equivalent := (shiftDesign.unitIV_eq_shockIV controls rank_controls has_intercept
    realizedShock regressor response relevant).2
  have coefficient : shiftDesign.unitIV controls realizedShock regressor response = 7 / 5 := by
    rw [ShiftShareIV.Design.unitIV, shiftDesign.residualized_instrument_moment controls rank_controls
      realizedShock response, shiftDesign.residualized_instrument_moment controls rank_controls
      realizedShock regressor, firstStage, reducedForm]
    norm_num
  exact ⟨coefficient, equivalent.symm.trans coefficient⟩

private def assignmentLaw : FiniteJointLaw Bool Bool where
  mass _ _ := 1 / 4
  mass_nonneg _ _ := by norm_num
  mass_sum := by norm_num [Fintype.sum_bool]

private def assignedShock (state j : Bool) : ℝ :=
  if state then (if j then 4 else 3) else (if j then 0 else 1)

private def aggregateWeight (cell j : Bool) : ℝ := if cell = j then 1 / 3 else 2 / 3

private def aggregateError (cell j : Bool) : ℝ :=
  (if cell then -1 else 1) * (if cell = j then 3 else 6)

private def weightedError (cell j : Bool) : ℝ := aggregateWeight cell j * aggregateError cell j

private def assignedDesign (cell : Bool) : ShiftShareIV.Design Bool Bool where
  weight := aggregateWeight cell
  weight_nonneg i := by cases cell <;> cases i <;> norm_num [aggregateWeight]
  weight_sum := by cases cell <;> norm_num [aggregateWeight, Fintype.sum_bool]
  share i j := if i = j then 1 else 0
  share_nonneg i j := by cases i <;> cases j <;> norm_num
  share_sum i := by cases i <;> norm_num [Fintype.sum_bool]

/-- The weighted errors have zero population mean even though a cell's error total need
not vanish. The positively correlated shocks share conditional mean two. -/
example :
    (∑ cell, ∑ state, assignmentLaw.mass cell state *
      (assignedDesign cell).unitMoment (assignedShock state) (aggregateError cell)) = 0 ∧
    (∑ j, weightedError false j) = 5 ∧
    (∑ cell, ∑ state, assignmentLaw.mass cell state *
      ((assignedShock state false - 2) * (assignedShock state true - 2))) = 2 := by
  refine ⟨assignmentLaw.expectedShiftShareUnitMoment_eq_zero assignedDesign assignedShock aggregateError
    2 ?_ ?_, ?_, ?_⟩
  · intro cell _ j
    cases cell <;> cases j <;>
      norm_num [FiniteJointLaw.conditionalShockMean, FiniteJointLaw.zMass, assignmentLaw,
        assignedShock, Fintype.sum_bool]
  · norm_num [FiniteJointLaw.zMass, assignmentLaw, assignedDesign, aggregateWeight, aggregateError,
      Fintype.sum_bool]
  · norm_num [weightedError, aggregateWeight, aggregateError, Fintype.sum_bool]
  · norm_num [assignmentLaw, assignedShock, Fintype.sum_bool]

end

end Econometrics.Estimation.Examples
