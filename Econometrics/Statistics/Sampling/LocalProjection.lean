module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # Residualized population local projections

Use centered L² variables. After partialling out controls, the coefficient is the
covariance of the residualized regressor with the outcome, divided by its variance.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Econometrics.Statistics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Population local-projection coefficient on a residualized treatment or innovation. -/
noncomputable def localProjectionCoefficient (residual outcome : H) : ℝ :=
  ⟪residual, outcome⟫ / ⟪residual, residual⟫

/-- The coefficient satisfies the residualized normal equation when the residual variance
is strictly positive. -/
theorem localProjectionCoefficient_normalEquation {residual outcome : H}
    (positive : 0 < ⟪residual, residual⟫) :
    ⟪residual, outcome - localProjectionCoefficient residual outcome • residual⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, localProjectionCoefficient,
    div_mul_cancel₀ _ positive.ne', sub_self]

/-- The coefficient recovers the loading on the residual whenever the remaining outcome is
orthogonal to it. This applies to the original outcome when the residual is orthogonal to
the controls. -/
theorem localProjectionCoefficient_eq_loading {residual remainder : H} (loading : ℝ)
    (positive : 0 < ⟪residual, residual⟫) (orthogonal : ⟪residual, remainder⟫ = 0) :
    localProjectionCoefficient residual (loading • residual + remainder) = loading := by
  rw [localProjectionCoefficient, inner_add_right, real_inner_smul_right, orthogonal, add_zero,
    mul_div_cancel_right₀ _ positive.ne']

/-- Partialling out controls preserves the shock coefficient in the joint population
projection. The fitted shock and the controls' outcome component lie in the control span.
The joint projection error is orthogonal to the shock and to the fitted shock. -/
theorem localProjectionCoefficient_eq_joint {residual fittedShock fittedOutcome outcome : H}
    (coefficient : ℝ) (positive : 0 < ⟪residual, residual⟫)
    (orthogonalShock : ⟪residual, fittedShock⟫ = 0)
    (orthogonalOutcome : ⟪residual, fittedOutcome⟫ = 0)
    (shockNormal : ⟪residual + fittedShock,
      outcome - coefficient • (residual + fittedShock) - fittedOutcome⟫ = 0)
    (controlNormal : ⟪fittedShock,
      outcome - coefficient • (residual + fittedShock) - fittedOutcome⟫ = 0) :
    localProjectionCoefficient residual outcome = coefficient := by
  rw [inner_add_left, controlNormal, add_zero, inner_sub_right, inner_sub_right,
    real_inner_smul_right, inner_add_right, orthogonalShock, orthogonalOutcome,
    add_zero, sub_zero] at shockNormal
  exact (div_eq_iff positive.ne').2 (sub_eq_zero.mp shockNormal)

end Econometrics.Statistics
