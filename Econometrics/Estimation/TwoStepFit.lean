module

public import Econometrics.Estimation.GMMWeights
public import Econometrics.Estimation.TwoStepSample
public import Econometrics.Estimation.TwoStepEfficiency
import Mathlib.Algebra.Order.Star.Real

/-! # Observable linear fits and consistency in the two-instrument experiment -/

@[expose] public section
open Filter MeasureTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology
noncomputable section
namespace Econometrics.Estimation

local instance {m n : Type*} [Finite m] [Finite n] : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

namespace TwoStepSample
open GMM

abbrev Weight := Matrix (Fin 2) (Fin 2) ℝ

/-- Identity-weighted preliminary fit. The parameter enters only via generated outcomes. -/
def preliminary (β : ℝ) (n : ℕ) (ω : Sample) :=
  linearEstimate (A n ω) 1 (q β n ω) 0

/-- Sample 2SLS uses the inverse empirical Gram, even though its limit is the identity. -/
def ivFit (β : ℝ) (n : ℕ) (ω : Sample) :=
  twoStageLeastSquares (A n ω) (H n ω) (q β n ω)

theorem ivFit_eq (β : ℝ) (n : ℕ) (ω : Sample) :
    ivFit β n ω = linearEstimate (A n ω) (H n ω)⁻¹ (q β n ω) :=
  (linearEstimate_inv_eq_twoStageLeastSquares _ _ _).symm

theorem preliminary_measurable (β : ℝ) (n : ℕ) : Measurable (preliminary β n) :=
  (measurable_pi_apply 0).comp (measurable_linearEstimate (A_measurable n)
    (show Measurable (fun _ : Sample => (1 : Weight)) from measurable_const) (q_measurable β n))

theorem A_consistent : TendstoInMeasure law A atTop (fun _ => A₀) :=
  tendstoInMeasure_of_tendsto_ae (fun n => (A_measurable n).aestronglyMeasurable) A_tendsto_ae

theorem H_consistent : TendstoInMeasure law H atTop (fun _ => 1) :=
  tendstoInMeasure_of_tendsto_ae (fun n => (H_measurable n).aestronglyMeasurable) H_tendsto_ae

theorem normal_identity_ne : (normal A₀ 1).det ≠ 0 :=
  normal_det_ne_zero A₀ 1 design_injective Matrix.PosDef.one

theorem normal_efficient_ne : (normal A₀ V⁻¹).det ≠ 0 :=
  normal_det_ne_zero A₀ V⁻¹ design_injective covariance_posDef.inv

private theorem ivNormal_ne : (ivNormal A₀ 1).det ≠ 0 := by
  simpa [ivNormal, normal] using normal_identity_ne

theorem preliminary_tendsto_ae (β : ℝ) :
    ∀ᵐ ω ∂law, Tendsto (fun n => preliminary β n ω) atTop (𝓝 β) := by
  filter_upwards [A_tendsto_ae, q_tendsto_ae β] with ω ha hq
  have h := tendsto_twoStageLeastSquares (β := fun _ => β) ha
    (tendsto_const_nhds (x := (1 : Weight))) hq (by simp) ivNormal_ne rfl
  have he (n : ℕ) : twoStageLeastSquares (A n ω) 1 (q β n ω) 0 = preliminary β n ω := by
    rw [← linearEstimate_inv_eq_twoStageLeastSquares, inv_one]
    rfl
  simpa only [he] using (tendsto_pi_nhds.mp h 0)

theorem preliminary_consistent (β : ℝ) :
    TendstoInMeasure law (preliminary β) atTop (fun _ => β) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (preliminary_measurable β n).aestronglyMeasurable) (preliminary_tendsto_ae β)

theorem ivFit_tendsto_ae (β : ℝ) :
    ∀ᵐ ω ∂law, Tendsto (fun n => ivFit β n ω) atTop (𝓝 fun _ => β) := by
  filter_upwards [A_tendsto_ae, H_tendsto_ae, q_tendsto_ae β] with ω ha hh hq
  exact tendsto_twoStageLeastSquares ha hh hq (by simp) ivNormal_ne rfl

set_option maxHeartbeats 600000 in
theorem iv_rank_failure :
    Tendsto (fun n => law {ω | (H n ω).det = 0 ∨ (ivNormal (A n ω) (H n ω)).det = 0})
      atTop (𝓝 0) :=
  tendsto_iv_rankFailure (p := fun n ω => (A n ω, H n ω)) (A := A₀) (G := 1)
    (tendstoInMeasure_prod_const A_consistent H_consistent)
    (by simp) ivNormal_ne

end TwoStepSample
end Econometrics.Estimation
