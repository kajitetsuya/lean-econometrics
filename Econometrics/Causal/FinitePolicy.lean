module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite treatment policies

The full model records a latent response type and the realized covariate and action.
Consistency selects the potential outcome at the realized action. The policy uses
the same response types and draws actions from covariate-specific probabilities.
-/

@[expose] public section

open scoped BigOperators
open Econometrics.Identification

namespace Econometrics.Causal.FinitePolicy

variable {X A Y U : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype U]

/-- A finite joint law of covariates, factual actions, and response types. -/
structure Model (X A Y U : Type*) [Fintype X] [Fintype A] [Fintype U] where
  response : U → A → Y
  mass : X → A → U → ℝ
  nonneg : ∀ x a u, 0 ≤ mass x a u
  normalized : (∑ x, ∑ a, ∑ u, mass x a u) = 1

/-- A stochastic action rule conditional on the baseline stratum. -/
structure Policy (X A : Type*) [Fintype A] where
  weight : X → A → ℝ
  nonneg : ∀ x a, 0 ≤ weight x a
  normalized : ∀ x, (∑ a, weight x a) = 1

namespace Model

/-- The joint mass of a stratum, factual action, and the response to a specified action. -/
noncomputable def responseCell (p : Model X A Y U) (x : X) (factual action : A) (y : Y) : ℝ := by
  classical
  exact ∑ u, if p.response u action = y then p.mass x factual u else 0

/-- The observed law selects the response to the factual action. -/
noncomputable def observed (p : Model X A Y U) (x : X) (a : A) (y : Y) : ℝ :=
  p.responseCell x a a y

/-- Marginal mass of a covariate/action cell in an observed law. -/
def actionMass (obs : X → A → Y → ℝ) (x : X) (a : A) : ℝ := ∑ y, obs x a y

/-- Marginal mass of a covariate stratum. -/
def stratumMass (obs : X → A → Y → ℝ) (x : X) : ℝ := ∑ a, actionMass obs x a

/-- Unnormalized arm outcome moment in the observed law. -/
def factualMoment (obs : X → A → Y → ℝ) (value : Y → ℝ) (x : X) (a : A) : ℝ :=
  ∑ y, obs x a y * value y

/-- The joint mass of the covariate and potential outcome in a prescribed arm. -/
noncomputable def potentialCell (p : Model X A Y U) (x : X) (a : A) (y : Y) : ℝ :=
  ∑ b, p.responseCell x b a y

/-- Unnormalized potential-outcome mean in the stratum. -/
noncomputable def potentialMoment (p : Model X A Y U) (value : Y → ℝ) (x : X) (a : A) : ℝ :=
  ∑ y, p.potentialCell x a y * value y

omit [Fintype Y] in
theorem responseCell_nonneg (p : Model X A Y U) (x : X) (b a : A) (y : Y) :
    0 ≤ p.responseCell x b a y := by
  classical
  exact Finset.sum_nonneg fun u _ => by
    split <;> first | exact p.nonneg x b u | exact le_refl 0

theorem sum_responseCell (p : Model X A Y U) (x : X) (b a : A) :
    (∑ y, p.responseCell x b a y) = ∑ u, p.mass x b u := by
  classical
  unfold responseCell
  rw [Finset.sum_comm]
  simp

theorem observed_normalized (p : Model X A Y U) :
    (∑ x, ∑ a, ∑ y, p.observed x a y) = 1 := by
  simpa only [observed, sum_responseCell] using p.normalized

theorem sum_potentialCell (p : Model X A Y U) (x : X) (a : A) :
    (∑ y, p.potentialCell x a y) = stratumMass p.observed x := by
  unfold potentialCell stratumMass actionMass observed
  rw [Finset.sum_comm]
  simp only [sum_responseCell]

omit [Fintype Y] in
theorem potentialCell_nonneg (p : Model X A Y U) (x : X) (a : A) (y : Y) :
    0 ≤ p.potentialCell x a y :=
  Finset.sum_nonneg fun b _ => p.responseCell_nonneg x b a y

theorem stratumMass_nonneg (p : Model X A Y U) (x : X) : 0 ≤ stratumMass p.observed x :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => p.responseCell_nonneg x a a y

theorem potentialMoment_eq_zero (p : Model X A Y U) (f : Y → ℝ) (x : X) (a : A)
    (hz : stratumMass p.observed x = 0) : p.potentialMoment f x a = 0 := by
  classical
  have hz' (y : Y) : p.potentialCell x a y = 0 := by
    apply le_antisymm _ (p.potentialCell_nonneg x a y)
    rw [← hz, ← p.sum_potentialCell x a]
    exact Finset.single_le_sum (fun j _ => p.potentialCell_nonneg x a j) (Finset.mem_univ y)
  simp [potentialMoment, hz']

/-- Equality of arm-conditional and stratum-conditional means, cross multiplied. -/
def MeanExchangeable (p : Model X A Y U) (value : Y → ℝ) : Prop :=
  ∀ x a, p.potentialMoment value x a * actionMass p.observed x a =
    factualMoment p.observed value x a * stratumMass p.observed x

/-- Conditional exchangeability for every outcome indicator. -/
def LawExchangeable (p : Model X A Y U) : Prop :=
  ∀ x a y, p.potentialCell x a y * actionMass p.observed x a =
    p.observed x a y * stratumMass p.observed x

theorem LawExchangeable.mean {p : Model X A Y U} (h : p.LawExchangeable) (value : Y → ℝ) :
    p.MeanExchangeable value := by
  intro x a
  unfold potentialMoment factualMoment
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (p.potentialCell x a y * actionMass p.observed x a) * value y := by ring
    _ = _ := by rw [h x a y]; ring

/-- Positive observation probability is needed on actions the policy can take. -/
def Overlap (p : Model X A Y U) (π : Policy X A) : Prop :=
  ∀ x a, 0 < stratumMass p.observed x → 0 < π.weight x a → 0 < actionMass p.observed x a

/-- A weighted policy target. Weights can be fixed, target-population density
ratios, or indicator weights for a subgroup. -/
noncomputable def policyMoment (p : Model X A Y U) (π : Policy X A) (f : Y → ℝ)
    (w : X → ℝ) : ℝ :=
  ∑ x, ∑ a, w x * π.weight x a * p.potentialMoment f x a

/-- Standardization in the observed law. Zero-weight terms use the zero convention
for a missing conditional mean. -/
noncomputable def standardized (obs : X → A → Y → ℝ) (π : Policy X A) (f : Y → ℝ)
    (w : X → ℝ) : ℝ :=
  ∑ x, ∑ a, w x * π.weight x a *
    (stratumMass obs x * factualMoment obs f x a / actionMass obs x a)

/-- Policy standardization under conditional mean exchangeability and overlap. -/
theorem policyMoment_eq_standardized (p : Model X A Y U) (π : Policy X A)
    (f : Y → ℝ) (w : X → ℝ) (hEx : p.MeanExchangeable f) (hOverlap : p.Overlap π) :
    p.policyMoment π f w = standardized p.observed π f w := by
  unfold policyMoment standardized
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hx : 0 < stratumMass p.observed x
  · by_cases ha : 0 < π.weight x a
    · have hn := (hOverlap x a hx ha).ne'
      congr 1
      exact (eq_div_iff hn).mpr ((hEx x a).trans (mul_comm _ _))
    · have hz := le_antisymm (le_of_not_gt ha) (π.nonneg x a)
      simp [hz]
  · have hz := le_antisymm (le_of_not_gt hx) (p.stratumMass_nonneg x)
    simp [hz, p.potentialMoment_eq_zero f x a hz]

/-- The observed inverse-probability weight evaluates to the standardization
functional, including strata or actions of zero observed mass. -/
theorem standardized_eq_weighted (obs : X → A → Y → ℝ) (π : Policy X A)
    (f : Y → ℝ) (w : X → ℝ) :
    standardized obs π f w =
      ∑ x, ∑ a, ∑ y, obs x a y * f y *
        (w x * π.weight x a * (stratumMass obs x / actionMass obs x a)) := by
  unfold standardized factualMoment
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  ring

/-- Identification permits an observed-law-dependent target weight. This includes
subgroup means with an observed subgroup mass and transported stratum weights. -/
theorem pointIdentified_policyMoment (p : Model X A Y U) (π : Policy X A)
    (f : Y → ℝ) (w : (X → A → Y → ℝ) → X → ℝ)
    (hEx : p.MeanExchangeable f) (hOverlap : p.Overlap π) :
    PointIdentified (fun q : Model X A Y U => q.MeanExchangeable f ∧ q.Overlap π)
      observed (fun q => q.policyMoment π f (w q.observed)) p.observed := by
  refine pointIdentified_of_constant p ⟨hEx,hOverlap⟩ rfl
    (t := standardized p.observed π f (w p.observed)) ?_
  intro q hq heq
  rw [q.policyMoment_eq_standardized π f _ hq.1 hq.2, heq]

/-- The difference between two policy means is identified with the same observed
target weights. Subgroup effects use the subgroup indicator divided by its mass. -/
theorem pointIdentified_policyContrast (p : Model X A Y U) (π ρ : Policy X A)
    (f : Y → ℝ) (w : (X → A → Y → ℝ) → X → ℝ)
    (hEx : p.MeanExchangeable f) (hπ : p.Overlap π) (hρ : p.Overlap ρ) :
    PointIdentified (fun q : Model X A Y U => q.MeanExchangeable f ∧ q.Overlap π ∧ q.Overlap ρ)
      observed (fun q => q.policyMoment π f (w q.observed) - q.policyMoment ρ f (w q.observed))
      p.observed := by
  refine pointIdentified_of_constant p ⟨hEx,hπ,hρ⟩ rfl
    (t := standardized p.observed π f (w p.observed) -
      standardized p.observed ρ f (w p.observed)) ?_
  intro q hq heq
  rw [q.policyMoment_eq_standardized π f _ hq.1 hq.2.1,
    q.policyMoment_eq_standardized ρ f _ hq.1 hq.2.2, heq]

/-- The policy outcome law can be evaluated at each singleton. -/
noncomputable def policyLaw (p : Model X A Y U) (π : Policy X A) (y : Y) : ℝ := by
  exact ∑ x, ∑ a, π.weight x a * p.potentialCell x a y

omit [Fintype Y] in
theorem policyLaw_nonneg (p : Model X A Y U) (π : Policy X A) (y : Y) : 0 ≤ p.policyLaw π y :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (π.nonneg x a) (p.potentialCell_nonneg x a y)

theorem policyLaw_normalized (p : Model X A Y U) (π : Policy X A) : (∑ y, p.policyLaw π y) = 1 := by
  have he (x : X) : (∑ y, ∑ a, π.weight x a * p.potentialCell x a y) =
      stratumMass p.observed x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_potentialCell]
    rw [← Finset.sum_mul, π.normalized, one_mul]
  unfold policyLaw
  rw [Finset.sum_comm]
  simp_rw [he]
  exact p.observed_normalized

open Classical in
theorem policyLaw_eq_indicator (p : Model X A Y U) (π : Policy X A) (y : Y) :
    p.policyLaw π y = p.policyMoment π (fun z => if z = y then 1 else 0) (fun _ => 1) := by
  unfold policyLaw policyMoment potentialMoment
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

/-- Law exchangeability identifies the entire policy response law. -/
theorem pointIdentified_policyLaw (p : Model X A Y U) (π : Policy X A)
    (hEx : p.LawExchangeable) (hOverlap : p.Overlap π) :
    PointIdentified (fun q : Model X A Y U => q.LawExchangeable ∧ q.Overlap π)
      observed (fun q => q.policyLaw π) p.observed := by
  classical
  refine pointIdentified_of_constant p ⟨hEx,hOverlap⟩ rfl
    (t := fun y => standardized p.observed π (fun z => if z = y then 1 else 0) (fun _ => 1)) ?_
  intro q hq heq
  funext y
  rw [q.policyLaw_eq_indicator, q.policyMoment_eq_standardized π _ _ (hq.1.mean _) hq.2, heq]

end Model
end Econometrics.Causal.FinitePolicy
