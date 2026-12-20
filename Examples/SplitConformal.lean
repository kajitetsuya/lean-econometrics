module

import Econometrics.Statistics.Prediction.SplitConformal
import Mathlib.Tactic

/-! # Absolute residuals from a fitted intercept -/

open MeasureTheory ProbabilityTheory Econometrics.Statistics.Prediction

namespace Econometrics.Examples.SplitConformal

/-- A constant predictor fitted by the mean of two training responses. -/
noncomputable def fit (z : ℝ × ℝ) : ℝ := (z.1 + z.2) / 2

noncomputable def residual (z : (ℝ × ℝ) × (Unit × ℝ)) : ℝ := |z.2.2 - fit z.1|

/-- The score learned from training responses 0 and 2 accepts response 2 with two
calibration responses 0 and 3 at cutoff 2. -/
theorem accepts_candidate :
    (2 : ℝ) ∈ responseSet residual (0, 2) (![ ((), (0 : ℝ)), ((), 3)]) () 2 := by
  classical
  change lowerRank _ (Fin.last 2) < 2
  have hv : Fin.lastCases (residual ((0, 2), ((), 2)))
      (fun j : Fin 2 => residual ((0, 2), ![((), (0 : ℝ)), ((), 3)] j)) =
      (fun i : Fin 3 => if i = 1 then (2 : ℝ) else 1) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      norm_num [residual, fit]
    | cast j =>
      rw [Fin.lastCases_castSucc]
      fin_cases j
      · change residual ((0, 2), ((), 0)) = (if (0 : Fin 3) = 1 then 2 else 1)
        norm_num [residual, fit]
      · change residual ((0, 2), ((), 3)) = (if (1 : Fin 3) = 1 then 2 else 1)
        norm_num [residual, fit]
  rw [hv]
  have hr : lowerRank (fun i : Fin 3 => if i = 1 then (2 : ℝ) else 1) (Fin.last 2) = 0 := by
    unfold lowerRank
    have hh : (Finset.univ.filter fun j : Fin 3 =>
        (if j = 1 then (2 : ℝ) else 1) < (if Fin.last 2 = 1 then (2 : ℝ) else 1)) = ∅ := by
      ext i
      fin_cases i <;> norm_num
    rw [hh]
    rfl
  omega

/-- The fitted mean's prediction set has marginal coverage at least three quarters. -/
theorem fitted_intercept_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {train : Ω → ℝ × ℝ}
    {held : Ω → Fin 4 → Unit × ℝ} (ht : Measurable train) (hh : Measurable held)
    (hex : Exchangeable μ held) (hi : IndepFun train held μ) :
    (3 / 4 : ℝ) ≤ μ.real {ω | (held ω (Fin.last 3)).2 ∈
      responseSet residual (train ω) (fun j => held ω j.castSucc) ()
        (adjustedRank 3 (3 / 4))} := by
  have hr : Measurable residual := by unfold residual fit; fun_prop
  simpa using splitConformal_adjusted_coverage ht hh hex hi hr (c := 3 / 4) (by norm_num)

end Econometrics.Examples.SplitConformal

#print axioms Econometrics.Examples.SplitConformal.fitted_intercept_coverage
