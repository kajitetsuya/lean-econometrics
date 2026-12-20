module

public import Econometrics.Estimation.TwoStepFit
public import Econometrics.Estimation.TwoStepWeightsSample
public import Econometrics.Statistics.Testing.NormalInterval
import Mathlib.Tactic.NormNum

/-! # Estimated weights and the feasible GMM variance

The covariance is computed at the identity-weighted fit on the same observations.
The estimator is total. Matrix inverse is zero at singular matrices.
-/

@[expose] public section

open Filter MeasureTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology
noncomputable section
namespace Econometrics.Estimation.TwoStepSample
open GMM

variable (β : ℝ)

def Vhat := residualCov β (preliminary β)

def twoStep (n : ℕ) (ω : Sample) :=
  linearEstimate (A n ω) (Vhat β n ω)⁻¹ (q β n ω)

def varianceHat (n : ℕ) (ω : Sample) :=
  sandwich (loading (A n ω) (Vhat β n ω)⁻¹) (Vhat β n ω) 0 0

theorem Vhat_measurable (n : ℕ) : Measurable (Vhat β n) :=
  residualCov_measurable β _ (preliminary_measurable β) n

theorem Vhat_consistent : TendstoInMeasure law (Vhat β) atTop (fun _ => V) :=
  residualCov_consistent β _ (preliminary_consistent β)

theorem weight_consistent :
    TendstoInMeasure law (fun n ω => (Vhat β n ω)⁻¹) atTop (fun _ => V⁻¹) :=
  tendstoInMeasure_inv (Vhat_consistent β) covariance_posDef.det_pos.ne'

theorem weight_measurable (n : ℕ) : Measurable (fun ω => (Vhat β n ω)⁻¹) :=
  measurable_inv_realMatrix.comp (Vhat_measurable β n)

theorem twoStep_measurable (n : ℕ) : Measurable (twoStep β n) :=
  measurable_linearEstimate (A_measurable n) (weight_measurable β n) (q_measurable β n)

private theorem eval_continuous :
    Continuous (fun m : Matrix (Fin 1) (Fin 1) ℝ => m 0 0) :=
  continuous_id.matrix_elem 0 0

theorem varianceHat_measurable (n : ℕ) : Measurable (varianceHat β n) :=
  eval_continuous.measurable.comp (measurable_sandwich
    (measurable_loading (A_measurable n) (weight_measurable β n)) (Vhat_measurable β n))

theorem varianceHat_consistent :
    TendstoInMeasure law (varianceHat β) atTop (fun _ => (8/13 : ℝ)) := by
  have h := tendstoInMeasure_efficient_sandwich (D := A₀) (V := V)
    A_consistent (Vhat_consistent β) covariance_posDef.det_pos.ne' normal_efficient_ne
  have hv := tendstoInMeasure_continuousAt_const
    (f := fun m : Matrix (Fin 1) (Fin 1) ℝ => m 0 0) h eval_continuous.continuousAt
  have he : sandwich (loading A₀ V⁻¹) V 0 0 = 8/13 := efficient_variance
  rw [he] at hv
  exact hv

/-- Both the inverse weight and fitted normal matrix are regular with probability
approaching one. No restriction is imposed on finite-sample rank. -/
theorem twoStep_rank_failure :
    Tendsto (fun n => law {ω | (Vhat β n ω).det = 0 ∨
      (normal (A n ω) (Vhat β n ω)⁻¹).det = 0}) atTop (𝓝 0) := by
  have hd : V.det ≠ 0 := covariance_posDef.det_pos.ne'
  have hn : (ivNormal A₀ V).det ≠ 0 := normal_efficient_ne
  have h := tendstoInMeasure_prod_const (E := Matrix (Fin 2) (Fin 1) ℝ) (F := Weight)
    A_consistent (Vhat_consistent β)
  exact tendsto_iv_rankFailure (A := A₀) (G := V)
    (p := fun n ω => (A n ω, Vhat β n ω)) h hd hn

theorem variance_failure :
    Tendsto (fun n => law.real {ω | varianceHat β n ω ≤ 0}) atTop (𝓝 0) :=
  tendsto_measureReal_nonpos_of_tendstoInMeasure (by norm_num : (0:ℝ) < 8/13)
    (varianceHat_consistent β)

/-- A singular normal matrix gives the zero estimate and a whole-line interval. -/
theorem singular_fallback (n : ℕ) (ω : Sample) (α : ℝ)
    (hs : (normal (A n ω) (Vhat β n ω)⁻¹).det = 0) :
    twoStep β n ω = 0 ∧
    normalContrastInterval (twoStep β n ω 0) (varianceHat β n ω) (Real.sqrt n) α = Set.univ := by
  have hz : (normal (A n ω) (Vhat β n ω)⁻¹)⁻¹ = 0 := by
    apply Matrix.nonsing_inv_apply_not_isUnit
    rw [hs]
    simp
  simp [twoStep, linearEstimate, varianceHat, loading, hz, sandwich, normalContrastInterval]

end Econometrics.Estimation.TwoStepSample
