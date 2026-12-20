module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Covariate adjustment from a finite observed law

The full probability law assigns mass to the covariate, treatment, and both potential
outcomes. Under consistency the observed law is the joint law of the covariate, treatment,
and the potential outcome selected by that treatment. An outcome index has a known
real value, which is used to form the potential-outcome and observed means.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal

/-- Joint law of the covariate, treatment, control outcome, and treated outcome. -/
structure AdjustmentModel (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- Joint probability mass, with the control outcome before the treated outcome. -/
  mass : X → Bool → Y → Y → ℝ
  mass_nonneg : ∀ x a y₀ y₁, 0 ≤ mass x a y₀ y₁
  mass_sum : (∑ x, ∑ a, ∑ y₀, ∑ y₁, mass x a y₀ y₁) = 1

namespace AdjustmentModel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Joint mass of the covariate, factual treatment, and the potential outcome for an arm. -/
def potentialLaw (model : AdjustmentModel X Y) (x : X) (assignment arm : Bool) (y : Y) :
    ℝ :=
  if arm then ∑ y₀, model.mass x assignment y₀ y else ∑ y₁, model.mass x assignment y y₁

/-- Joint observed probability mass, obtained by selecting the factual potential outcome. -/
def observedLaw (model : AdjustmentModel X Y) (x : X) (a : Bool) (y : Y) : ℝ :=
  model.potentialLaw x a a y

/-- Joint mass of a covariate and treatment cell. -/
def armMass (observed : X → Bool → Y → ℝ) (x : X) (a : Bool) : ℝ :=
  ∑ y, observed x a y

/-- Marginal mass of a covariate stratum. -/
def covariateMass (observed : X → Bool → Y → ℝ) (x : X) : ℝ :=
  ∑ a, armMass observed x a

/-- Unnormalized observed outcome moment within a covariate and treatment cell. -/
def armMoment (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (x : X) (a : Bool) : ℝ :=
  ∑ y, observed x a y * value y

/-- Unnormalized potential-outcome moment within a covariate stratum, over both factual arms. -/
def stratumMoment (model : AdjustmentModel X Y) (value : Y → ℝ) (x : X) (arm : Bool) : ℝ :=
  ∑ a, ∑ y, model.potentialLaw x a arm y * value y

/-- Full-law mean of the potential outcome for the specified arm. -/
def armMean (model : AdjustmentModel X Y) (value : Y → ℝ) (arm : Bool) : ℝ :=
  ∑ x, model.stratumMoment value x arm

/-- Full-law average treatment effect. -/
def ate (model : AdjustmentModel X Y) (value : Y → ℝ) : ℝ :=
  model.armMean value true - model.armMean value false

/-- Within each positive-mass stratum, the mean potential outcome agrees with its mean among
units assigned to that arm whenever the latter is defined. The equality is cross-multiplied
so that an empty arm imposes no restriction on its missing potential-outcome mean. -/
def MeanExchangeable (model : AdjustmentModel X Y) (value : Y → ℝ) : Prop :=
  ∀ x a, 0 < covariateMass model.observedLaw x →
    model.stratumMoment value x a * armMass model.observedLaw x a =
      armMoment value model.observedLaw x a * covariateMass model.observedLaw x

/-- Each arm has positive probability in every positive-mass covariate stratum. -/
def PositiveOverlap (model : AdjustmentModel X Y) : Prop :=
  ∀ x a, 0 < covariateMass model.observedLaw x → 0 < armMass model.observedLaw x a

/-- Standardized arm mean. A zero-mass cell uses the zero convention for division. -/
noncomputable def standardizedMean (value : Y → ℝ) (observed : X → Bool → Y → ℝ) (arm : Bool) : ℝ :=
  ∑ x, covariateMass observed x * (armMoment value observed x arm / armMass observed x arm)

theorem potentialLaw_nonneg (model : AdjustmentModel X Y) (x : X) (a arm : Bool) (y : Y) :
    0 ≤ model.potentialLaw x a arm y := by
  cases arm
  · exact Finset.sum_nonneg fun y₁ _ => model.mass_nonneg x a y y₁
  · exact Finset.sum_nonneg fun y₀ _ => model.mass_nonneg x a y₀ y

theorem observedLaw_nonneg (model : AdjustmentModel X Y) (x : X) (a : Bool) (y : Y) :
    0 ≤ model.observedLaw x a y :=
  model.potentialLaw_nonneg x a a y

theorem sum_potentialLaw (model : AdjustmentModel X Y) (x : X) (a arm : Bool) :
    (∑ y, model.potentialLaw x a arm y) = ∑ y₀, ∑ y₁, model.mass x a y₀ y₁ := by
  cases arm
  · rfl
  · exact Finset.sum_comm

theorem observedLaw_sum (model : AdjustmentModel X Y) :
    (∑ x, ∑ a, ∑ y, model.observedLaw x a y) = 1 := by
  simpa only [observedLaw, sum_potentialLaw] using model.mass_sum

theorem covariateMass_nonneg (model : AdjustmentModel X Y) (x : X) :
    0 ≤ covariateMass model.observedLaw x :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => model.observedLaw_nonneg x a y

private theorem potentialLaw_le_covariateMass (model : AdjustmentModel X Y) (x : X)
    (a arm : Bool) (y : Y) :
    model.potentialLaw x a arm y ≤ covariateMass model.observedLaw x := by
  classical
  calc
    _ ≤ ∑ u, model.potentialLaw x a arm u :=
      Finset.single_le_sum (fun u _ => model.potentialLaw_nonneg x a arm u) (Finset.mem_univ y)
    _ = armMass model.observedLaw x a := by
      simp only [armMass, observedLaw, sum_potentialLaw]
    _ ≤ _ := Finset.single_le_sum
      (fun b _ => Finset.sum_nonneg fun u _ => model.observedLaw_nonneg x b u) (Finset.mem_univ a)

theorem stratumMoment_eq_zero (model : AdjustmentModel X Y) (value : Y → ℝ) (x : X)
    (arm : Bool) (hzero : covariateMass model.observedLaw x = 0) :
    model.stratumMoment value x arm = 0 := by
  have hmass (a : Bool) (y : Y) : model.potentialLaw x a arm y = 0 :=
    le_antisymm (hzero ▸ model.potentialLaw_le_covariateMass x a arm y)
      (model.potentialLaw_nonneg x a arm y)
  simp [stratumMoment, hmass]

/-- Conditional mean exchangeability and overlap yield the observed-law adjustment formula. -/
theorem armMean_eq_standardizedMean (model : AdjustmentModel X Y) (value : Y → ℝ) (arm : Bool)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap) :
    model.armMean value arm = standardizedMean value model.observedLaw arm := by
  unfold armMean standardizedMean
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hpos : 0 < covariateMass model.observedLaw x
  · have hcell := hOverlap x arm hpos
    rw [← mul_div_assoc]
    exact (eq_div_iff hcell.ne').2 (by rw [hExchange x arm hpos, mul_comm])
  · have hzero := le_antisymm (le_of_not_gt hpos) (model.covariateMass_nonneg x)
    rw [model.stratumMoment_eq_zero value x arm hzero, hzero, zero_mul]

/-- The arm mean is point identified at an observed law attained by an admissible model. -/
theorem pointIdentified_armMean (value : Y → ℝ) (arm : Bool) (model : AdjustmentModel X Y)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap) :
    Identification.PointIdentified
      (fun m : AdjustmentModel X Y => m.MeanExchangeable value ∧ m.PositiveOverlap)
      observedLaw (fun m => m.armMean value arm) model.observedLaw := by
  apply Identification.pointIdentified_of_constant model ⟨hExchange, hOverlap⟩ rfl
    (t := standardizedMean value model.observedLaw arm)
  intro m hm hobs
  rw [m.armMean_eq_standardizedMean value arm hm.1 hm.2, hobs]

/-- The difference of standardized arm means is the average treatment effect. -/
theorem ate_eq_standardized (model : AdjustmentModel X Y) (value : Y → ℝ)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap) :
    model.ate value =
      standardizedMean value model.observedLaw true - standardizedMean value model.observedLaw false := by
  unfold ate
  rw [model.armMean_eq_standardizedMean value true hExchange hOverlap,
    model.armMean_eq_standardizedMean value false hExchange hOverlap]

/-- The average treatment effect is point identified at an observed law attained by an
admissible model. -/
theorem pointIdentified_ate (value : Y → ℝ) (model : AdjustmentModel X Y)
    (hExchange : model.MeanExchangeable value) (hOverlap : model.PositiveOverlap) :
    Identification.PointIdentified
      (fun m : AdjustmentModel X Y => m.MeanExchangeable value ∧ m.PositiveOverlap)
      observedLaw (fun m => m.ate value) model.observedLaw := by
  apply Identification.pointIdentified_of_constant model ⟨hExchange, hOverlap⟩ rfl
    (t := standardizedMean value model.observedLaw true -
      standardizedMean value model.observedLaw false)
  intro m hm hobs
  rw [m.ate_eq_standardized value hm.1 hm.2, hobs]

end AdjustmentModel

end Econometrics.Causal
