module

public import EconometricsExamples.ContinuousAdjustment
public import EconometricsExamples.ContinuousAdjustmentFailure
public import Econometrics.Causal.MeanIdentification
public import Econometrics.Causal.MeanWeighting
import Mathlib.Tactic.NormNum

/-! # Standardization and weighting in the continuous design -/

@[expose] public section
open MeasureTheory Econometrics.Identification Econometrics.Causal
open Econometrics.Causal.MeanAdjustment
noncomputable section
namespace Econometrics.Examples.ContinuousAdjustment

theorem consistency (a : Bool) : ConsistentInArm μ A a Y (V a) := by
  exact Filter.Eventually.of_forall fun ω h => by rw [Y, h]

theorem exchangeability (a : Bool) : MeanExchangeable μ X A (V a) :=
  of_covariates μ X_meas A_meas (response_meas a)

theorem positive (a : Bool) : ∀ᵐ x ∂μ.map X, 0 < e a x :=
  (overlap a).mono fun _ h => lt_of_lt_of_le (by norm_num) h

theorem standardized_arm (a : Bool) :
    standardized (observed μ X A Y) a = ∫ ω, V a ω ∂μ :=
  standardized_of_version X_meas A_meas Y_meas Y_int (V_int a) (consistency a)
    (exchangeability a) (Econometrics.Examples.ContinuousAdjustment.propensity a) (positive a)

theorem ipw_arm (a : Bool) :
    Integrable (ipw X A Y a (e a)) μ ∧ (∫ ω, ipw X A Y a (e a) ω ∂μ) = ∫ ω, V a ω ∂μ :=
  ipw_bounded X_meas A_meas Y_int (V_int a) (consistency a) (exchangeability a)
    (Econometrics.Examples.ContinuousAdjustment.propensity a) (by norm_num : (0 : ℝ) < 1/4) (overlap a)

theorem standardized_ate :
    standardized (observed μ X A Y) true - standardized (observed μ X A Y) false = 3/2 := by
  rw [standardized_arm, standardized_arm, ate]

theorem weighted_ate :
    (∫ ω, ipw X A Y true (e true) ω - ipw X A Y false (e false) ω ∂μ) = 3/2 := by
  rw [integral_sub (ipw_arm true).1 (ipw_arm false).1, (ipw_arm true).2, (ipw_arm false).2, ate]

theorem identified :
    PointIdentified (admissible X A Y false true) (fun n => observed n.1 X A Y)
      (fun n => ∫ ω, n.2 true ω - n.2 false ω ∂n.1) (observed μ X A Y) := by
  apply pointIdentified_ate X_meas A_meas Y_meas (μ,V)
  refine ⟨inferInstance, Y_int, fun a _ => ⟨V_int a, consistency a, exchangeability a, ?_⟩⟩
  have h := (Econometrics.Examples.ContinuousAdjustment.propensity a).unique (propensity_version X_meas A_meas Y_meas a)
  filter_upwards [h, positive a] with x he hp using he ▸ hp

theorem NoOverlap.exchangeability (b a : Bool) :
    MeanExchangeable μ X NoOverlap.treatment (NoOverlap.response b a ∘ X) :=
  of_covariates μ X_meas NoOverlap.treatment_meas (NoOverlap.feasible b a).1

#print axioms standardized_ate
#print axioms weighted_ate
#print axioms identified
#print axioms NoOverlap.exchangeability
#print axioms ipw_subgroup

end Econometrics.Examples.ContinuousAdjustment
