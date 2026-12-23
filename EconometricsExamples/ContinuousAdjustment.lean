module

public import EconometricsExamples.ContinuousAdjustmentLaw
public import Econometrics.Causal.MeanAdjustment

/-! # Conditional treatment probability in the continuous design -/

@[expose] public section

open MeasureTheory Set Econometrics.Causal.MeanAdjustment
noncomputable section
namespace Econometrics.Examples.ContinuousAdjustment

theorem propensity (a : Bool) : Version μ X (selected A a) (e a) :=
  ⟨e_meas a, e_int a, fun s _ => propensity_identity a s⟩

#print axioms independent
#print axioms propensity
#print axioms overlap
#print axioms ate
end Econometrics.Examples.ContinuousAdjustment
