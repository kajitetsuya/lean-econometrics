module

public import Econometrics.Estimation.GMMEfficiency
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A two-instrument heteroskedastic model

The efficient loading puts a negative coefficient on the first moment.
Both loadings are left inverses of the population design.
-/

@[expose] public section

open scoped Matrix
open Econometrics.Estimation.GMM
namespace Econometrics.Estimation.TwoStepSample

local notation "D₀" => (!![1; 2] : Matrix (Fin 2) (Fin 1) ℝ)
local notation "Σ₀" => (!![5/2, 3/2; 3/2, 5/2] : Matrix (Fin 2) (Fin 2) ℝ)

theorem design_injective : Function.Injective (D₀).mulVec := by
  intro x y h
  funext i
  fin_cases i
  simpa [Matrix.mulVec, dotProduct] using congrFun h 0

theorem covariance_posDef : (Σ₀).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  · intro x hx
    rw [show star x = x from rfl]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
    have hp : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra! h
      have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
      exact hx (by funext i; fin_cases i <;> assumption)
    nlinarith [sq_nonneg (x 0 + x 1)]

theorem covariance_inverse : Σ₀⁻¹ = !![5/8, -3/8; -3/8, 5/8] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem identity_loading : loading D₀ 1 = !![1/5, 2/5] := by
  have hi : (normal D₀ 1)⁻¹ = !![1/5] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    norm_num [normal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [loading, hi]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [Matrix.mul_apply]

theorem efficient_loading : loading D₀ Σ₀⁻¹ = !![-1/13, 7/13] := by
  have hi : (normal D₀ Σ₀⁻¹)⁻¹ = !![8/13] := by
    apply Matrix.inv_eq_right_inv
    rw [covariance_inverse]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [normal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [loading, hi, covariance_inverse]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem identity_variance : sandwich (loading D₀ 1) Σ₀ 0 0 = 37/50 := by
  rw [identity_loading]
  norm_num [sandwich, Matrix.mul_apply, Fin.sum_univ_two]

theorem efficient_variance : sandwich (loading D₀ Σ₀⁻¹) Σ₀ 0 0 = 8/13 := by
  rw [efficient_loading]
  norm_num [sandwich, Matrix.mul_apply, Fin.sum_univ_two]

/-- The efficient value is a lower bound for all positive definite fixed weights. -/
theorem efficiency_bound (W : Matrix (Fin 2) (Fin 2) ℝ) (h : W.PosDef) :
    8/13 ≤ sandwich (loading D₀ W) Σ₀ 0 0 := by
  have he := sandwich_weighting_efficiency D₀ W Σ₀ design_injective h covariance_posDef
  have hd := he.diag_nonneg (i := 0)
  rw [Matrix.sub_apply, efficient_variance] at hd
  exact sub_nonneg.mp hd

end Econometrics.Estimation.TwoStepSample
