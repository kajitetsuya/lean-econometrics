module

public import Econometrics.Causal.Adjustment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inverse weighting and doubly robust population scores

These are exact finite population expectations under an observed probability law. The
candidate functions are fixed inputs. No sampling, nuisance estimation, or cross-fitting
is assumed. Covariate strata with zero marginal mass contribute zero.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.AdjustmentModel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- True arm probability conditional on the covariate. The value at zero marginal mass is zero. -/
noncomputable def armPropensity (observed : X → Bool → Y → ℝ) (x : X) (arm : Bool) : ℝ :=
  armMass observed x arm / covariateMass observed x

omit [Fintype X] in
/-- The conditional arm probabilities sum to one on a nonzero-mass stratum. -/
theorem sum_armPropensity (observed : X → Bool → Y → ℝ) (x : X)
    (hx : covariateMass observed x ≠ 0) :
    (∑ arm, armPropensity observed x arm) = 1 := by
  simp only [armPropensity, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hx

theorem armPropensity_pos (model : AdjustmentModel X Y) (hOverlap : model.PositiveOverlap)
    (x : X) (arm : Bool) (hx : 0 < covariateMass model.observedLaw x) :
    0 < armPropensity model.observedLaw x arm :=
  div_pos (hOverlap x arm hx) hx

/-- Observed outcome regression within an arm and covariate cell. -/
noncomputable def armRegression (value : Y → ℝ) (observed : X → Bool → Y → ℝ)
    (x : X) (arm : Bool) : ℝ :=
  armMoment value observed x arm / armMass observed x arm

omit [Fintype X] [Fintype Y] in
/-- Inverse-probability score for one arm and one observation. -/
noncomputable def ipwScore (value : Y → ℝ) (e : X → ℝ) (arm : Bool)
    (x : X) (a : Bool) (y : Y) : ℝ :=
  if a = arm then value y / e x else 0

omit [Fintype X] [Fintype Y] in
/-- Augmented score using a candidate regression and a weighted observed residual. -/
noncomputable def drScore (value : Y → ℝ) (e m : X → ℝ) (arm : Bool)
    (x : X) (a : Bool) (y : Y) : ℝ :=
  m x + (if a = arm then (value y - m x) / e x else 0)

/-- Expectation of a score under the finite observed law. -/
def observedScoreMean (observed score : X → Bool → Y → ℝ) : ℝ :=
  ∑ x, ∑ a, ∑ y, observed x a y * score x a y

/-- Population mean of the observed IPW score. -/
noncomputable def ipwArmMean (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (arm : Bool)
    (e : X → ℝ) : ℝ :=
  observedScoreMean observed (ipwScore value e arm)

/-- Population mean of the observed augmented inverse-probability score. -/
noncomputable def drArmMean (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (arm : Bool)
    (e m : X → ℝ) : ℝ :=
  observedScoreMean observed (drScore value e m arm)

/-- The exact population bias term obtained by pairing propensity and regression errors. -/
noncomputable def armBias (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (arm : Bool)
    (e m : X → ℝ) : ℝ :=
  ∑ x, covariateMass observed x *
    ((m x - armRegression value observed x arm) * (1 - armPropensity observed x arm / e x))

omit [Fintype X] in
private theorem sum_select_arm (observed : X → Bool → Y → ℝ) (x : X) (arm : Bool)
    (f : Y → ℝ) :
    (∑ a, ∑ y, observed x a y * (if a = arm then f y else 0)) =
      ∑ y, observed x arm y * f y := by
  rw [Finset.sum_eq_single arm]
  · simp
  · intro a _ h
    simp [h]
  · simp

/-- The expected weighting score can be evaluated from the observable cell totals. -/
theorem ipwArmMean_eq_stratumFormula (value : Y → ℝ) (observed : X → Bool → Y → ℝ)
    (arm : Bool) (e : X → ℝ) :
    ipwArmMean value observed arm e = ∑ x, armMoment value observed x arm / e x := by
  unfold ipwArmMean observedScoreMean ipwScore
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_select_arm]
  simp only [armMoment, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- The expected augmentation equals regression averaging plus the weighted observed
outcome residual in each stratum. -/
theorem drArmMean_eq_stratumFormula (value : Y → ℝ) (observed : X → Bool → Y → ℝ)
    (arm : Bool) (e m : X → ℝ) :
    drArmMean value observed arm e m =
      ∑ x, (covariateMass observed x * m x +
        (armMoment value observed x arm - armMass observed x arm * m x) / e x) := by
  unfold drArmMean observedScoreMean drScore
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_select_arm]
  simp only [covariateMass, armMoment, armMass, Finset.sum_mul, div_eq_mul_inv,
    ← mul_assoc, mul_sub, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem drArmMean_zero_regression (value : Y → ℝ) (observed : X → Bool → Y → ℝ)
    (arm : Bool) (e : X → ℝ) :
    drArmMean value observed arm e (fun _ => 0) = ipwArmMean value observed arm e := by
  simp [drArmMean_eq_stratumFormula, ipwArmMean_eq_stratumFormula]

private theorem observedLaw_eq_zero_of_covariateMass_eq_zero (model : AdjustmentModel X Y)
    (x : X) (hzero : covariateMass model.observedLaw x = 0) (a : Bool) (y : Y) :
    model.observedLaw x a y = 0 := by
  classical
  have hle : model.observedLaw x a y ≤ covariateMass model.observedLaw x := by
    calc
      _ ≤ armMass model.observedLaw x a := Finset.single_le_sum
        (fun u _ => model.observedLaw_nonneg x a u) (Finset.mem_univ y)
      _ ≤ _ := Finset.single_le_sum (fun b _ =>
        Finset.sum_nonneg fun u _ => model.observedLaw_nonneg x b u) (Finset.mem_univ a)
  exact le_antisymm (hzero ▸ hle) (model.observedLaw_nonneg x a y)

/-- The augmented score's population bias is the exact covariate-weighted product of
regression and relative propensity errors. Only supported candidate propensities must
be nonzero. -/
theorem drArmMean_sub_armMean (model : AdjustmentModel X Y) (value : Y → ℝ) (arm : Bool)
    (e m : X → ℝ) (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap)
    (he : ∀ x, 0 < covariateMass model.observedLaw x → e x ≠ 0) :
    drArmMean value model.observedLaw arm e m - model.armMean value arm =
      armBias value model.observedLaw arm e m := by
  rw [drArmMean_eq_stratumFormula, model.armMean_eq_standardizedMean value arm hExchange hOverlap]
  unfold standardizedMean armBias armRegression armPropensity
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < covariateMass model.observedLaw x
  · field_simp [hx.ne', (hOverlap x arm hx).ne', he x hx]
    ring
  · have hzero : covariateMass model.observedLaw x = 0 :=
      le_antisymm (le_of_not_gt hx) (model.covariateMass_nonneg x)
    simp [hzero, armMoment, armMass, model.observedLaw_eq_zero_of_covariateMass_eq_zero x hzero]

/-- A correct propensity gives the causal arm mean for any candidate outcome regression. -/
theorem drArmMean_eq_armMean_of_propensity (model : AdjustmentModel X Y)
    (value : Y → ℝ) (arm : Bool) (e m : X → ℝ)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap)
    (he : ∀ x, 0 < covariateMass model.observedLaw x → e x ≠ 0)
    (hCorrect : ∀ x, 0 < covariateMass model.observedLaw x →
      e x = armPropensity model.observedLaw x arm) :
    drArmMean value model.observedLaw arm e m = model.armMean value arm := by
  apply sub_eq_zero.mp
  rw [model.drArmMean_sub_armMean value arm e m hExchange hOverlap he]
  unfold armBias
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : 0 < covariateMass model.observedLaw x
  · rw [← hCorrect x hx, div_self (he x hx), sub_self, mul_zero, mul_zero]
  · have hzero := le_antisymm (le_of_not_gt hx) (model.covariateMass_nonneg x)
    rw [hzero, zero_mul]

/-- A correct outcome regression gives the causal arm mean for any nonzero candidate
propensity on the supported strata. -/
theorem drArmMean_eq_armMean_of_regression (model : AdjustmentModel X Y)
    (value : Y → ℝ) (arm : Bool) (e m : X → ℝ)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap)
    (he : ∀ x, 0 < covariateMass model.observedLaw x → e x ≠ 0)
    (hCorrect : ∀ x, 0 < covariateMass model.observedLaw x →
      m x = armRegression value model.observedLaw x arm) :
    drArmMean value model.observedLaw arm e m = model.armMean value arm := by
  apply sub_eq_zero.mp
  rw [model.drArmMean_sub_armMean value arm e m hExchange hOverlap he]
  unfold armBias
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : 0 < covariateMass model.observedLaw x
  · rw [hCorrect x hx, sub_self, zero_mul, mul_zero]
  · have hzero := le_antisymm (le_of_not_gt hx) (model.covariateMass_nonneg x)
    rw [hzero, zero_mul]

/-- Inverse weighting with the true propensity recovers the causal arm mean. -/
theorem ipwArmMean_eq_armMean (model : AdjustmentModel X Y) (value : Y → ℝ) (arm : Bool)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap) :
    ipwArmMean value model.observedLaw arm (fun x => armPropensity model.observedLaw x arm) =
      model.armMean value arm := by
  rw [← drArmMean_zero_regression]
  exact model.drArmMean_eq_armMean_of_propensity value arm _ _ hExchange hOverlap
    (fun x hx => (model.armPropensity_pos hOverlap x arm hx).ne') (fun _ _ => rfl)

/-- Contrast of the two observed inverse-probability score means. -/
noncomputable def ipwATE (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (e : X → Bool → ℝ) : ℝ :=
  ipwArmMean value observed true (fun x => e x true) -
    ipwArmMean value observed false (fun x => e x false)

/-- Contrast of the two observed augmented score means. -/
noncomputable def drATE (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (e m : X → Bool → ℝ) : ℝ :=
  drArmMean value observed true (fun x => e x true) (fun x => m x true) -
    drArmMean value observed false (fun x => e x false) (fun x => m x false)

/-- Inverse weighting with the true propensities recovers the average treatment effect. -/
theorem ipwATE_eq_ate (model : AdjustmentModel X Y) (value : Y → ℝ)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap) :
    ipwATE value model.observedLaw (armPropensity model.observedLaw) = model.ate value := by
  unfold ipwATE ate
  rw [model.ipwArmMean_eq_armMean value true hExchange hOverlap,
    model.ipwArmMean_eq_armMean value false hExchange hOverlap]

/-- ATE bias is the treated-arm bias minus the control-arm bias. -/
theorem drATE_sub_ate (model : AdjustmentModel X Y) (value : Y → ℝ) (e m : X → Bool → ℝ)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap)
    (he : ∀ x arm, 0 < covariateMass model.observedLaw x → e x arm ≠ 0) :
    drATE value model.observedLaw e m - model.ate value =
      armBias value model.observedLaw true (fun x => e x true) (fun x => m x true) -
        armBias value model.observedLaw false (fun x => e x false) (fun x => m x false) := by
  unfold drATE ate
  rw [← model.drArmMean_sub_armMean value true _ _ hExchange hOverlap (fun x => he x true),
    ← model.drArmMean_sub_armMean value false _ _ hExchange hOverlap (fun x => he x false)]
  ring

/-- Each arm needs one correct nuisance on the supported covariates. The correct nuisance
can differ between arms. -/
theorem drATE_eq_ate (model : AdjustmentModel X Y) (value : Y → ℝ) (e m : X → Bool → ℝ)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap)
    (he : ∀ x arm, 0 < covariateMass model.observedLaw x → e x arm ≠ 0)
    (hCorrect : ∀ arm,
      (∀ x, 0 < covariateMass model.observedLaw x → e x arm = armPropensity model.observedLaw x arm) ∨
      (∀ x, 0 < covariateMass model.observedLaw x →
        m x arm = armRegression value model.observedLaw x arm)) :
    drATE value model.observedLaw e m = model.ate value := by
  have harm (arm : Bool) :
      drArmMean value model.observedLaw arm (fun x => e x arm) (fun x => m x arm) =
        model.armMean value arm := by
    rcases hCorrect arm with hPropensity | hRegression
    · exact model.drArmMean_eq_armMean_of_propensity value arm _ _ hExchange hOverlap
        (fun x => he x arm) hPropensity
    · exact model.drArmMean_eq_armMean_of_regression value arm _ _ hExchange hOverlap
        (fun x => he x arm) hRegression
  simp only [drATE, ate, harm]

end Econometrics.Causal.AdjustmentModel
