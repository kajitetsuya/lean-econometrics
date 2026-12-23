module

import Econometrics.Estimation.GMMEfficiency
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Econometrics.Estimation.GMM
open Econometrics.Estimation MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Econometrics.Estimation.Examples

private def D : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
private noncomputable def W : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1/4]
private def V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 4]

private theorem V_det : V.det = 4 := by
  norm_num [V, Matrix.det_fin_two]

private theorem W_eq : V⁻¹ = W := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, V, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem normal_identity_weight : normal D (1 : Matrix (Fin 2) (Fin 2) ℝ) =
    !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [normal, D, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem normal_efficient_weight : normal D W = !![5/4] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [normal, D, W, Matrix.mul_apply, Fin.sum_univ_two]

private theorem inv_fin1 (a : ℝ) (ha : a ≠ 0) :
    (Matrix.of (fun _ _ : Fin 1 => a))⁻¹ = Matrix.of (fun _ _ : Fin 1 => a⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, inv_mul_cancel₀ ha]

private theorem load_identity : loading D (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1/2, 1/2] := by
  unfold loading
  rw [normal_identity_weight, Matrix.mul_one]
  change (Matrix.of (fun _ _ : Fin 1 => (2 : ℝ)))⁻¹ * Dᵀ = _
  rw [inv_fin1 2 (by norm_num)]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [D, Matrix.mul_apply]

private theorem load_efficient : loading D W = !![4/5, 1/5] := by
  unfold loading
  rw [normal_efficient_weight]
  change (Matrix.of (fun _ _ : Fin 1 => (5/4 : ℝ)))⁻¹ * (Dᵀ * W) = _
  rw [inv_fin1 _ (by norm_num)]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [D, W, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two scalar moments with variances one and four give a strict efficiency gain
from the inverse covariance weight. -/
example :
    sandwich (loading D (1 : Matrix (Fin 2) (Fin 2) ℝ)) V 0 0 = 5/4 ∧
    sandwich (loading D V⁻¹) V 0 0 = 4/5 ∧ (4/5 : ℝ) < 5/4 := by
  rw [W_eq, load_identity, load_efficient]
  norm_num [sandwich, V, Matrix.mul_apply, Fin.sum_univ_two]

/-- A sample fit with two moments and one coefficient obeys the exact score identity. -/
example (y : Fin 2 → ℝ) (β : Fin 1 → ℝ) :
    linearEstimate D W y - β = -(loading D W *ᵥ (D *ᵥ β - y)) := by
  apply linearEstimate_sub
  rw [normal_efficient_weight]
  norm_num

/-- When the two-moment score has the specified Gaussian limit, the efficient
coefficient limit has covariance four fifths. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin 2 → ℝ) (hS : HasGaussianLaw S μ) (hV : scoreCovariance μ S = V) :
    HasGaussianLaw (fun ω => -(loading D W *ᵥ S ω)) μ ∧
      scoreCovariance μ (fun ω => -(loading D W *ᵥ S ω)) 0 0 = 4/5 := by
  obtain ⟨hLaw, hCov⟩ := gaussian_error_covariance D W S hS
  refine ⟨hLaw, ?_⟩
  rw [hCov, hV, load_efficient]
  norm_num [sandwich, V, Matrix.mul_apply, Fin.sum_univ_two]

end Econometrics.Estimation.Examples
