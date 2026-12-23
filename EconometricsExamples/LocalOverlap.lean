module

import EconometricsExamples.ContinuousAdjustmentFailure
import Econometrics.Causal.MeanSelection

/-! # Standardizing on the supported part of a deterministic policy -/

open MeasureTheory Set Econometrics.Causal Econometrics.Causal.MeanAdjustment
open Econometrics.Examples.ContinuousAdjustment
open Econometrics.Examples.ContinuousAdjustment.NoOverlap
noncomputable section
namespace Econometrics.Examples.LocalOverlap

/-- The full-population overlap condition fails. -/
theorem unsupported : ¬ (∀ᵐ x ∂μ.map X, 0 < selected threshold true x) := no_overlap

/-- On x > 1/2 the conditional mean can still be integrated. Here the
constant unit response gives an unnormalized treated mass of one half. -/
theorem supported :
    (∫ x in Ioi (1/2 : ℝ), (selected threshold true / selected threshold true) x
      ∂μ.map X) = 1/2 := by
  have hp : ∀ᵐ x ∂μ.map X, x ∈ Ioi (1/2 : ℝ) → 0 < selected threshold true x := by
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [selected, threshold, ite_eq_left (mem_Ioi.mp hx)]
    norm_num
  have hc : ConsistentInArm μ treatment true (fun _ => (1 : ℝ)) (fun _ => 1) :=
    Filter.Eventually.of_forall fun _ _ => rfl
  have hm : MeanExchangeable μ X treatment (fun _ => 1) :=
    of_covariates μ X_meas treatment_meas (g := fun _ => 1) measurable_const
  have hb : Version μ X (selected treatment true * (fun _ => 1)) (selected threshold true) := by
    rw [show (fun _ : ℝ × ℝ => (1:ℝ)) = 1 from rfl, mul_one]
    exact NoOverlap.propensity
  rw [(standardization_on measurableSet_Ioi X_meas treatment_meas
    (integrable_const _) (integrable_const _) hc hm NoOverlap.propensity hb hp).2,
    setIntegral_const, smul_eq_mul, mul_one,
    ← map_measureReal_apply X_meas measurableSet_Ioi, X_law,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, uniform_cdf (by norm_num)]
  norm_num

#print axioms supported
#print axioms unsupported
end Econometrics.Examples.LocalOverlap
