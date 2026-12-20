module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Star.Real

/-!
# Block Frisch–Waugh–Lovell theorem

The coefficient of a regressor block in a joint least-squares fit equals the coefficient
from regressing its residualized response on its residualized columns. Rank is imposed
on the controls and the residualized regressor block.
-/

@[expose] public section

open scoped Matrix

namespace Econometrics.Estimation

variable {N J K : Type*}

/-- Concatenate the control and target columns without identifying their index types. -/
def blockDesign (C : Matrix N J ℝ) (X : Matrix N K ℝ) : Matrix N (J ⊕ K) ℝ :=
  Matrix.fromCols C X

variable [Fintype N] [Fintype J] [Fintype K] [DecidableEq N] [DecidableEq J] [DecidableEq K]

omit [Fintype J] [DecidableEq J] [DecidableEq N] in
/-- Least squares in its Gram-inverse form. Under full column rank it solves the normal
equations uniquely. -/
noncomputable def leastSquares (X : Matrix N K ℝ) (y : N → ℝ) : K → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

omit [Fintype K] [DecidableEq K] in
/-- The orthogonal residualizer for the span of the control columns. -/
noncomputable def residualizer (C : Matrix N J ℝ) : Matrix N N ℝ :=
  1 - C * (Cᵀ * C)⁻¹ * Cᵀ

omit [Fintype J] [DecidableEq J] [DecidableEq N] in
private theorem gram_isUnit_det (X : Matrix N K ℝ) (hX : Function.Injective X.mulVec) :
    IsUnit (Xᵀ * X).det := by
  classical
  have hp : (Xᵀ * X).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.one_mul, Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : Matrix N N ℝ).PosDef).conjTranspose_mul_mul_same hX
  exact (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit

omit [Fintype J] [DecidableEq J] [DecidableEq N] in
/-- The canonical coefficient solves the Gram normal equations. -/
theorem leastSquares_normalEquation (X : Matrix N K ℝ) (y : N → ℝ)
    (hX : Function.Injective X.mulVec) :
    (Xᵀ * X) *ᵥ leastSquares X y = Xᵀ *ᵥ y := by
  rw [leastSquares, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (gram_isUnit_det X hX),
    Matrix.one_mulVec]

omit [Fintype J] [DecidableEq J] [DecidableEq N] in
/-- Least-squares residuals are orthogonal to the design columns. -/
theorem leastSquares_residual_normal (X : Matrix N K ℝ) (y : N → ℝ)
    (hX : Function.Injective X.mulVec) :
    Xᵀ *ᵥ (y - X *ᵥ leastSquares X y) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, leastSquares_normalEquation X y hX, sub_self]

omit [Fintype J] [DecidableEq J] [DecidableEq N] in
/-- Under full column rank, residual orthogonality uniquely determines the coefficient. -/
theorem eq_leastSquares_of_residual_normal (X : Matrix N K ℝ) (y : N → ℝ) (b : K → ℝ)
    (hX : Function.Injective X.mulVec) (hb : Xᵀ *ᵥ (y - X *ᵥ b) = 0) :
    b = leastSquares X y := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hb
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (gram_isUnit_det X hX))
  rw [leastSquares_normalEquation X y hX]
  exact (sub_eq_zero.mp hb).symm

omit [Fintype K] [DecidableEq K] in
/-- Applying the control residualizer produces the residual of the control-only fit. -/
theorem residualizer_mulVec (C : Matrix N J ℝ) (y : N → ℝ) :
    residualizer C *ᵥ y = y - C *ᵥ leastSquares C y := by
  simp only [residualizer, leastSquares, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] in
theorem residualizer_transpose (C : Matrix N J ℝ) : (residualizer C)ᵀ = residualizer C := by
  have hGram : (Cᵀ * C)ᵀ = Cᵀ * C := by simp [Matrix.transpose_mul]
  have hInv : ((Cᵀ * C)⁻¹)ᵀ = (Cᵀ * C)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGram]
  simp only [residualizer, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, hInv, Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] in
/-- Residualization removes the control columns. -/
theorem residualizer_mul_controls (C : Matrix N J ℝ) (hC : Function.Injective C.mulVec) :
    residualizer C * C = 0 := by
  unfold residualizer
  rw [Matrix.sub_mul, Matrix.one_mul]
  have hc : C * (Cᵀ * C)⁻¹ * Cᵀ * C = C := by
    calc
      _ = C * ((Cᵀ * C)⁻¹ * (Cᵀ * C)) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [Matrix.nonsing_inv_mul _ (gram_isUnit_det C hC), Matrix.mul_one]
  rw [hc, sub_self]

omit [Fintype K] [DecidableEq K] in
theorem controls_transpose_mul_residualizer (C : Matrix N J ℝ)
    (hC : Function.Injective C.mulVec) : Cᵀ * residualizer C = 0 := by
  simpa only [Matrix.transpose_mul, residualizer_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose (residualizer_mul_controls C hC)

omit [Fintype K] [DecidableEq K] in
/-- Residualized vectors are in the Euclidean orthogonal complement of the controls. -/
theorem controls_transpose_mulVec_residualizer (C : Matrix N J ℝ)
    (hC : Function.Injective C.mulVec) (y : N → ℝ) :
    Cᵀ *ᵥ (residualizer C *ᵥ y) = 0 := by
  rw [Matrix.mulVec_mulVec, controls_transpose_mul_residualizer C hC, Matrix.zero_mulVec]

omit [Fintype K] [DecidableEq K] in
/-- The Euclidean inner product of a control fitted value and any residualized vector is zero. -/
theorem dotProduct_controls_residualized (C : Matrix N J ℝ)
    (hC : Function.Injective C.mulVec) (a : J → ℝ) (y : N → ℝ) :
    (C *ᵥ a) ⬝ᵥ (residualizer C *ᵥ y) = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    controls_transpose_mulVec_residualizer C hC, dotProduct_zero]

omit [Fintype K] [DecidableEq K] in
/-- The residualizer fixes every vector already orthogonal to the controls. -/
theorem residualizer_fixes (C : Matrix N J ℝ) (y : N → ℝ) (hy : Cᵀ *ᵥ y = 0) :
    residualizer C *ᵥ y = y := by
  rw [residualizer_mulVec, leastSquares, hy, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

omit [Fintype K] [DecidableEq K] in
/-- The residualizer is an idempotent Euclidean projection. -/
theorem residualizer_idempotent (C : Matrix N J ℝ) (hC : Function.Injective C.mulVec) :
    residualizer C * residualizer C = residualizer C := by
  calc
    _ = residualizer C * (1 - C * (Cᵀ * C)⁻¹ * Cᵀ) := rfl
    _ = _ := by
      rw [mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        residualizer_mul_controls C hC, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

omit [DecidableEq K] in
/-- Full rank of the controls and of the residualized block implies full joint column rank. -/
theorem blockDesign_injective (C : Matrix N J ℝ) (X : Matrix N K ℝ)
    (hC : Function.Injective C.mulVec) (hX : Function.Injective (residualizer C * X).mulVec) :
    Function.Injective (blockDesign C X).mulVec := by
  intro a b hab
  have hz : blockDesign C X *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  have hr := congrArg (residualizer C).mulVec hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero, blockDesign, Matrix.mul_fromCols,
    residualizer_mul_controls C hC, Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add] at hr
  have hR : (a - b) ∘ Sum.inr = 0 := hX (hr.trans (Matrix.mulVec_zero _).symm)
  rw [blockDesign, Matrix.fromCols_mulVec, hR, Matrix.mulVec_zero, add_zero] at hz
  have hL : (a - b) ∘ Sum.inl = 0 := hC (hz.trans (Matrix.mulVec_zero _).symm)
  apply sub_eq_zero.mp
  funext j
  cases j with
  | inl j => exact congrFun hL j
  | inr k => exact congrFun hR k

/-- Block Frisch–Waugh–Lovell. The target coefficients from the joint regression equal
the regression of the residualized response on the residualized target columns. -/
theorem frischWaughLovell (C : Matrix N J ℝ) (X : Matrix N K ℝ) (y : N → ℝ)
    (hC : Function.Injective C.mulVec) (hX : Function.Injective (residualizer C * X).mulVec) :
    (fun k => leastSquares (blockDesign C X) y (Sum.inr k)) =
      leastSquares (residualizer C * X) (residualizer C *ᵥ y) := by
  let b := leastSquares (blockDesign C X) y
  let q := b ∘ Sum.inr
  let r := y - blockDesign C X *ᵥ b
  have hnormal : (blockDesign C X)ᵀ *ᵥ r = 0 :=
    leastSquares_residual_normal (blockDesign C X) y (blockDesign_injective C X hC hX)
  change (Matrix.fromCols C X)ᵀ *ᵥ r = 0 at hnormal
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mulVec] at hnormal
  have hCr : Cᵀ *ᵥ r = 0 := funext fun j => congrFun hnormal (Sum.inl j)
  have hXr : Xᵀ *ᵥ r = 0 := funext fun k => congrFun hnormal (Sum.inr k)
  have hfix : residualizer C *ᵥ r = r := residualizer_fixes C r hCr
  have hres : residualizer C *ᵥ y - (residualizer C * X) *ᵥ q = r := by
    rw [← hfix]
    change _ = residualizer C *ᵥ (y - Matrix.fromCols C X *ᵥ b)
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_fromCols, residualizer_mul_controls C hC,
      Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add]
  have hPartial : (residualizer C * X)ᵀ *ᵥ
      (residualizer C *ᵥ y - (residualizer C * X) *ᵥ q) = 0 := by
    rw [hres, Matrix.transpose_mul, residualizer_transpose, ← Matrix.mulVec_mulVec, hfix, hXr]
  exact eq_leastSquares_of_residual_normal (residualizer C * X) (residualizer C *ᵥ y) q hX hPartial

end Econometrics.Estimation
