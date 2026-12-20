module

import Econometrics.Estimation.PanelWithin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A balanced panel with one unit and two dates

The varying regressor takes values zero and two. The outcome has unit effect one
and slope two. A separate constant regressor is annihilated by the within transformation.
-/

open scoped Matrix BigOperators
open Econometrics.Estimation Econometrics.Estimation.PanelWithin

namespace Econometrics.Examples.PanelWithin

private def X : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ := Matrix.of fun r _ => 2 * (r.2 : ℕ)
private def y (r : Fin 1 × Fin 2) : ℝ := 1 + 2 * X r 0

private theorem within_X_early : withinDesign X (0, 0) 0 = -1 := by
  norm_num [withinDesign, withinPanel, within, timeMean, X, Fin.sum_univ_two]

private theorem rank_X : Function.Injective (withinDesign X).mulVec := by
  intro b c h
  have he := congrFun h (0, 0)
  have he' : -b 0 = -c 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, within_X_early] using he
  funext j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact neg_injective he'

private theorem within_fit : withinPanel y = withinDesign X *ᵥ (fun _ => 2) := by
  funext r
  rcases r with ⟨i,t⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  fin_cases t <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_one, withinDesign, withinPanel,
      within, timeMean, X, y, Fin.sum_univ_two]

example : (fun j => leastSquares (blockDesign (unitDummies (I := Fin 1) (T := Fin 2)) X) y
    (Sum.inr j)) = fun _ => 2 := by
  rw [← leastSquares_within_eq_unitDummies X y rank_X]
  symm
  apply eq_leastSquares_of_residual_normal _ _ _ rank_X
  rw [within_fit, sub_self, Matrix.mulVec_zero]

example (a : Fin 1 → ℝ) : withinPanel (fun r : Fin 1 × Fin 2 => a r.1) = 0 := by
  funext r
  exact congrFun (within_const (T := Fin 2) (a r.1)) r.2

end Econometrics.Examples.PanelWithin
