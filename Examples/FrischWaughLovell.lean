module

import Econometrics.Estimation.FrischWaughLovell
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Partialling out an intercept
-/

open scoped BigOperators Matrix

namespace Econometrics.Estimation.Examples

noncomputable section

private def intercept : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 1]
private def regressor : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 2]
private def outcome : Fin 3 → ℝ := ![1, 4, 5]
private def centeredRegressor : Matrix (Fin 3) (Fin 1) ℝ := !![-1; 0; 1]
private def centeredOutcome : Fin 3 → ℝ := ![-7 / 3, 2 / 3, 5 / 3]

private theorem scalarInverse (a : ℝ) (ha : a ≠ 0) :
    ((!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) = !![a⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, ha]

private theorem injective_singleColumn {X : Matrix (Fin 3) (Fin 1) ℝ} {i : Fin 3}
    (hne : X i 0 ≠ 0) : Function.Injective X.mulVec := by
  intro a b eq
  funext j
  have atRow := congrFun eq i
  have column : j = 0 := Subsingleton.elim _ _
  subst j
  apply mul_left_cancel₀ hne
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using atRow

private theorem interceptRank : Function.Injective intercept.mulVec :=
  injective_singleColumn (i := 0) (by norm_num [intercept])

private theorem interceptGram : interceptᵀ * intercept = !![3] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [intercept, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem scalarInterceptInverse : (interceptᵀ * intercept)⁻¹ = !![1 / 3] := by
  rw [interceptGram]
  simpa only [one_div] using scalarInverse 3 (by norm_num)

private theorem residualized_regressor : residualizer intercept * regressor = centeredRegressor := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [residualizer, scalarInterceptInverse, intercept, regressor, centeredRegressor,
      Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Function.swap, dotProduct, Matrix.one_apply, Fin.sum_univ_succ]

private theorem residualized_outcome : residualizer intercept *ᵥ outcome = centeredOutcome := by
  funext i
  fin_cases i <;>
    norm_num [residualizer, scalarInterceptInverse, intercept, outcome, centeredOutcome,
      Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, Matrix.vecHead, Function.swap, dotProduct, Matrix.one_apply, Fin.sum_univ_succ]

private theorem ordinaryGram : regressorᵀ * regressor = !![5] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [regressor, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem centeredGram : centeredRegressorᵀ * centeredRegressor = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [centeredRegressor, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem ordinary_slope : leastSquares regressor outcome 0 = 14 / 5 := by
  rw [leastSquares, ordinaryGram, scalarInverse 5 (by norm_num)]
  norm_num [regressor, outcome, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem residualized_slope :
    leastSquares (residualizer intercept * regressor) (residualizer intercept *ᵥ outcome) 0 = 2 := by
  rw [residualized_regressor, residualized_outcome, leastSquares, centeredGram,
    scalarInverse 2 (by norm_num)]
  norm_num [centeredRegressor, centeredOutcome, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Including the intercept gives slope two, as does regressing the residualized outcome
on the residualized regressor. Through the origin on the raw data the slope is fourteen fifths. -/
example :
    leastSquares (blockDesign intercept regressor) outcome (Sum.inr 0) = 2 ∧
    leastSquares (residualizer intercept * regressor) (residualizer intercept *ᵥ outcome) 0 = 2 ∧
    leastSquares regressor outcome 0 = 14 / 5 := by
  have residualRank : Function.Injective (residualizer intercept * regressor).mulVec := by
    rw [residualized_regressor]
    exact injective_singleColumn (i := 0) (by norm_num [centeredRegressor])
  have fit := frischWaughLovell intercept regressor outcome interceptRank residualRank
  exact ⟨(congrFun fit 0).trans residualized_slope, residualized_slope, ordinary_slope⟩

/-- The residualized regressor has zero sum across observations. -/
example : ∑ i, (residualizer intercept * regressor) i 0 = 0 := by
  rw [residualized_regressor]
  norm_num [centeredRegressor, Fin.sum_univ_succ]

/-- Duplicating the intercept as the target regressor makes the residualized rank fail. -/
example : ¬ Function.Injective (residualizer intercept * intercept).mulVec := by
  rw [residualizer_mul_controls intercept interceptRank]
  intro injective
  have equal : (0 : Fin 1 → ℝ) = 1 := injective (by simp)
  have atFirst := congrFun equal 0
  norm_num at atFirst

end

end Econometrics.Estimation.Examples
