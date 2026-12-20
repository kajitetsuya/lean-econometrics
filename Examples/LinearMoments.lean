module

import Econometrics.Identification.LinearMoments
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Identification in a rank-deficient linear moment model

The row matrix `[1, 1]` observes the sum of two coefficients. At an observed sum of
one, the first coordinate varies across solutions and the sum is point identified.
Requiring the second coordinate to be zero leaves a unique feasible coefficient.
-/

namespace Econometrics.Identification.Examples

private def momentMatrix : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

private noncomputable def momentMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  momentMatrix.mulVecLin

private noncomputable def sumContrast : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0 : Fin 1)).comp momentMap

private theorem momentMap_apply (β : Fin 2 → ℝ) (i : Fin 1) :
    momentMap β i = β 0 + β 1 := by
  fin_cases i
  simp [momentMap, momentMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private def observed : Fin 1 → ℝ := ![1]

private def leftSolution : Fin 2 → ℝ := ![1, 0]

private def rightSolution : Fin 2 → ℝ := ![0, 1]

private theorem leftSolution_solves : momentMap leftSolution = observed := by
  ext i
  fin_cases i
  simp [momentMap_apply, leftSolution, observed]

private theorem rightSolution_solves : momentMap rightSolution = observed := by
  ext i
  fin_cases i
  simp [momentMap_apply, rightSolution, observed]

private theorem first_coordinates_ne : leftSolution 0 ≠ rightSolution 0 := by
  simp [leftSolution, rightSolution]

/-- The vectors `(1, 0)` and `(0, 1)` both solve the moment equation. -/
example :
    momentMap leftSolution = observed ∧ momentMap rightSolution = observed ∧
      leftSolution 0 ≠ rightSolution 0 :=
  ⟨leftSolution_solves, rightSolution_solves, first_coordinates_ne⟩

/-- The first coefficient varies across solutions in the unrestricted model. -/
example : ¬ PointIdentified (fun _ => True) momentMap (fun β => β 0) observed :=
  not_pointIdentified_of_ne leftSolution rightSolution trivial leftSolution_solves
    trivial rightSolution_solves first_coordinates_ne

/-- The linear contrast equals the sum of the two entries. -/
example (β : Fin 2 → ℝ) : sumContrast β = β 0 + β 1 :=
  momentMap_apply β 0

/-- The sum is point identified by the kernel criterion. -/
example : PointIdentified (fun _ => True) momentMap sumContrast observed := by
  apply (pointIdentified_linearMap_iff_ker_le momentMap sumContrast leftSolution_solves).2
  intro β hβ
  rw [LinearMap.mem_ker] at hβ ⊢
  change momentMap β 0 = 0
  exact congrFun hβ 0

private theorem momentMap_ker_ne_bot : LinearMap.ker momentMap ≠ ⊥ := by
  intro hker
  have hmem : leftSolution - rightSolution ∈ LinearMap.ker momentMap := by
    rw [LinearMap.mem_ker, map_sub, leftSolution_solves, rightSolution_solves, sub_self]
  rw [hker, Submodule.mem_bot, sub_eq_zero] at hmem
  exact first_coordinates_ne (congrFun hmem 0)

/-- Restricting the second coefficient to zero identifies the whole vector.
The unrestricted moment map has a nontrivial kernel. -/
example :
    PointIdentified (fun β => β 1 = 0) momentMap id observed ∧
      LinearMap.ker momentMap ≠ ⊥ := by
  refine ⟨pointIdentified_of_constant (t := leftSolution) leftSolution rfl leftSolution_solves ?_,
    momentMap_ker_ne_bot⟩
  intro β hsecond hobs
  have hfirst := congrFun hobs 0
  rw [momentMap_apply, hsecond, add_zero] at hfirst
  funext i
  fin_cases i
  · exact hfirst
  · exact hsecond

end Econometrics.Identification.Examples
