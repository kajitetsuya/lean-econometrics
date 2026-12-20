module

public import Econometrics.Inference.Overidentification

/-! Two moments for one parameter, and the just-identified boundary. -/

@[expose] public section

open Module MeasureTheory ProbabilityTheory Econometrics.Statistics
open Econometrics.Inference.Overidentification
open scoped RealInnerProductSpace

namespace Econometrics.Examples.Overidentification

local notation "Moment" => EuclideanSpace ℝ (Fin 2)
noncomputable abbrev axis := EuclideanSpace.basisFun (Fin 2) ℝ

/-- Only the first of two moment coordinates varies with the parameter. -/
noncomputable def derivative : ℝ →L[ℝ] Moment :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (axis 0)

private theorem derivative_injective : Function.Injective derivative :=
  smul_left_injective ℝ (axis.orthonormal.ne_zero 0)

theorem residual_rank : finrank ℝ (residualSpace derivative) = 1 := by
  rw [finrank_residualSpace derivative derivative_injective]
  simp

/-- A score of `(3,4)` and a correction of `-3` leave the fitted moment `(0,4)`. -/
theorem projected_score :
    (residualSpace derivative).starProjection ((3 : ℝ) • axis 0 + (4 : ℝ) • axis 1) =
      (4 : ℝ) • axis 1 := by
  have hfit : (3 : ℝ) • axis 0 + (4 : ℝ) • axis 1 + derivative (-3) = (4 : ℝ) • axis 1 := by
    change (3 : ℝ) • axis 0 + (4 : ℝ) • axis 1 + (-3 : ℝ) • axis 0 = _
    rw [neg_smul]
    abel
  have hnormal : derivative.adjoint ((4 : ℝ) • axis 1) = 0 := by
    have horth : ⟪axis 1, axis 0⟫ = 0 := axis.orthonormal.inner_eq_zero (by decide)
    apply (@inner_self_eq_zero ℝ ℝ _ _ _).mp
    rw [derivative.adjoint_inner_left]
    change ⟪(4 : ℝ) • axis 1, derivative.adjoint ((4 : ℝ) • axis 1) • axis 0⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  exact (fitted_eq_projection derivative _ (-3) (by rw [hfit, hnormal])).symm.trans hfit

theorem statistic_at_fitted_moment :
    statistic (ContinuousLinearMap.id ℝ Moment) ((4 : ℝ) • axis 1) = 16 := by
  rw [statistic, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    norm_smul, axis.orthonormal.norm_eq_one]
  norm_num [Real.norm_eq_abs]

/-- The value sixteen is attained by the correction `-3` and bounds every other
correction's identity-weight criterion from below. -/
theorem minimized_criterion (b : ℝ) :
    statistic (ContinuousLinearMap.id ℝ Moment)
        ((3 : ℝ) • axis 0 + (4 : ℝ) • axis 1 + derivative b) =
      (3 + b) ^ 2 + 16 := by
  have horth : ⟪axis 0, axis 1⟫ = 0 := axis.orthonormal.inner_eq_zero (by decide)
  have heq : (3 : ℝ) • axis 0 + (4 : ℝ) • axis 1 + derivative b =
      (3 + b) • axis 0 + (4 : ℝ) • axis 1 := by
    change (3 : ℝ) • axis 0 + (4 : ℝ) • axis 1 + b • axis 0 = _
    rw [add_smul]
    abel
  have hinner : ⟪(3 + b) • axis 0, (4 : ℝ) • axis 1⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  rw [heq, statistic, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    norm_add_sq_real, hinner, mul_zero, add_zero]
  simp only [norm_smul, axis.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  norm_num

theorem two_moment_null_law :
    (stdGaussian Moment).map (fun x => ‖(residualSpace derivative).orthogonalProjectionOnto x‖ ^ 2) =
      centralChiSquare 1 := by
  rw [map_normSq_projection_stdGaussian, residual_rank]

theorem just_identified_null_law :
    (stdGaussian ℝ).map
      (fun x => ‖(residualSpace (ContinuousLinearMap.id ℝ ℝ)).orthogonalProjectionOnto x‖ ^ 2) =
      Measure.dirac 0 := by
  calc
    _ = centralChiSquare (finrank ℝ (residualSpace (ContinuousLinearMap.id ℝ ℝ))) :=
      map_normSq_projection_stdGaussian (residualSpace (ContinuousLinearMap.id ℝ ℝ))
    _ = _ := by
      rw [finrank_residualSpace _ (fun _ _ h => h), Nat.sub_self, centralChiSquare_zero]

end Econometrics.Examples.Overidentification
