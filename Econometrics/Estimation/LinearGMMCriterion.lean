module

public import Econometrics.Estimation.GMM
import Mathlib.Tactic.Abel

/-! # Unique minimization of the linear GMM criterion -/

@[expose] public section

open scoped Matrix

namespace Econometrics.Estimation.GMM

/-- With full column rank and positive definite weights the linear GMM fit
strictly improves on every different coefficient. The normal equation removes
both cross terms in the change of the weighted criterion. -/
theorem linearEstimate_strict_minimum {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (A : Matrix I K ℝ) (W : Matrix I I ℝ) (q : I → ℝ)
    (hA : Function.Injective A.mulVec) (hW : W.PosDef)
    (b : K → ℝ) (hb : b ≠ linearEstimate A W q) :
    criterion W (A *ᵥ linearEstimate A W q - q) < criterion W (A *ᵥ b - q) := by
  let r := A *ᵥ linearEstimate A W q - q
  let d := b - linearEstimate A W q
  have hd : A *ᵥ d ≠ 0 := by
    intro h
    exact hb (sub_eq_zero.mp (hA (show A *ᵥ d = A *ᵥ 0 by rw [h, Matrix.mulVec_zero])))
  have hpos : 0 < (A *ᵥ d) ⬝ᵥ (W *ᵥ (A *ᵥ d)) := hW.dotProduct_mulVec_pos hd
  have hn : (Aᵀ * W) *ᵥ r = 0 :=
    linearEstimate_normal_eq A W q (normal_det_ne_zero A W hA hW)
  have h₁ : (A *ᵥ d) ⬝ᵥ (W *ᵥ r) = 0 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hn, dotProduct_zero]
  have hsym : Wᵀ = W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq
  have h₂ : r ⬝ᵥ (W *ᵥ (A *ᵥ d)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm, h₁]
  have hr : A *ᵥ b - q = r + A *ᵥ d := by
    unfold r d
    rw [Matrix.mulVec_sub]
    abel
  change criterion W r < _
  rw [hr, criterion, criterion, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, h₁, h₂, add_zero, zero_add]
  exact lt_add_of_pos_right _ hpos

end Econometrics.Estimation.GMM
