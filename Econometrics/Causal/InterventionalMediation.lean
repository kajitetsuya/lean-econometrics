module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stochastic mediator interventions

Within each baseline stratum the mediator is drawn from its arm-specific
population distribution, independently of the response type whose outcome is
evaluated at that draw. The two potential mediator/outcome responses are therefore
averaged separately.
-/

@[expose] public section

open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.InterventionalMediation

variable {X M Y U : Type*} [Fintype X] [Fintype M] [Fintype Y] [Fintype U]

/-- Full law of baseline stratum, factual arm, and response type. -/
structure Model (X M Y U : Type*) [Fintype X] [Fintype U] where
  mediator : U → Bool → M
  response : U → Bool → M → Y
  mass : X → Bool → U → ℝ
  nonneg : ∀ x a u, 0 ≤ mass x a u
  normalized : (∑ x, ∑ a, ∑ u, mass x a u) = 1

namespace Model

/-- The recorded mediator and outcome select the factual treatment history. -/
noncomputable def observed (p : Model X M Y U) (x : X) (a : Bool) (m : M) (y : Y) : ℝ := by
  classical
  exact ∑ u, if p.mediator u a = m ∧ p.response u a m = y then p.mass x a u else 0

def mediatorMass (obs : X → Bool → M → Y → ℝ) (x : X) (a : Bool) (m : M) : ℝ :=
  ∑ y, obs x a m y

def armMass (obs : X → Bool → M → Y → ℝ) (x : X) (a : Bool) : ℝ :=
  ∑ m, mediatorMass obs x a m

def baselineMass (obs : X → Bool → M → Y → ℝ) (x : X) : ℝ :=
  ∑ a, armMass obs x a

def recordedMoment (obs : X → Bool → M → Y → ℝ) (f : Y → ℝ)
    (x : X) (a : Bool) (m : M) : ℝ := ∑ y, obs x a m y * f y

noncomputable def potentialMediatorMass (p : Model X M Y U) (x : X)
    (a : Bool) (m : M) : ℝ := by
  classical
  exact ∑ b, ∑ u, if p.mediator u a = m then p.mass x b u else 0

def potentialOutcomeMoment (p : Model X M Y U) (f : Y → ℝ)
    (x : X) (a : Bool) (m : M) : ℝ :=
  ∑ b, ∑ u, p.mass x b u * f (p.response u a m)

open Classical in
omit [Fintype M] in
theorem mediatorMass_eq (p : Model X M Y U) (x : X) (a : Bool) (m : M) :
    mediatorMass p.observed x a m =
      ∑ u, if p.mediator u a = m then p.mass x a u else 0 := by
  classical
  unfold mediatorMass observed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : p.mediator u a = m <;> simp [h]

theorem baselineMass_eq (p : Model X M Y U) (x : X) :
    baselineMass p.observed x = ∑ a, ∑ u, p.mass x a u := by
  classical
  unfold baselineMass armMass
  simp_rw [p.mediatorMass_eq]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp

omit [Fintype M] [Fintype Y] in
theorem potentialMediatorMass_nonneg (p : Model X M Y U) (x : X) (a : Bool) (m : M) :
    0 ≤ p.potentialMediatorMass x a m := by
  classical
  unfold potentialMediatorMass
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun u _ => ?_
  split <;> first | exact p.nonneg x b u | exact le_rfl

theorem potentialMediatorMass_le (p : Model X M Y U) (x : X) (a : Bool) (m : M) :
    p.potentialMediatorMass x a m ≤ baselineMass p.observed x := by
  classical
  rw [p.baselineMass_eq]
  unfold potentialMediatorMass
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun u _ => ?_
  split <;> first | exact le_rfl | exact p.nonneg x b u

/-- Arm exchangeability for the mediator indicators. -/
def MediatorExchangeable (p : Model X M Y U) : Prop :=
  ∀ x a m, p.potentialMediatorMass x a m * armMass p.observed x a =
    mediatorMass p.observed x a m * baselineMass p.observed x

/-- Conditional mean exchangeability for the outcome at an arm and mediator.
This compares the full stratum to the factual arm-and-mediator cell. -/
def ResponseExchangeable (p : Model X M Y U) (f : Y → ℝ) : Prop :=
  ∀ x a m, p.potentialOutcomeMoment f x a m * mediatorMass p.observed x a m =
    recordedMoment p.observed f x a m * baselineMass p.observed x

/-- Only mediator values in the intervention support require outcome overlap. -/
def Overlap (p : Model X M Y U) (a drawArm : Bool) : Prop :=
  ∀ x m, 0 < p.potentialMediatorMass x drawArm m →
    0 < armMass p.observed x drawArm ∧ 0 < mediatorMass p.observed x a m

/-- Outcome mean for treatment a and an independent mediator draw from drawArm. -/
noncomputable def intervention (p : Model X M Y U) (f : Y → ℝ)
    (a drawArm : Bool) : ℝ :=
  ∑ x, ∑ m, (p.potentialMediatorMass x drawArm m / baselineMass p.observed x) *
    p.potentialOutcomeMoment f x a m

/-- Observed-law standardization with a stochastic mediator draw. -/
noncomputable def functional (obs : X → Bool → M → Y → ℝ) (f : Y → ℝ)
    (a drawArm : Bool) : ℝ :=
  ∑ x, ∑ m, (mediatorMass obs x drawArm m / armMass obs x drawArm) *
    (baselineMass obs x * (recordedMoment obs f x a m / mediatorMass obs x a m))

/-- The stochastic mediator experiment is identified from the observed outcome
regressions and the arm-specific mediator probabilities. -/
theorem intervention_eq_functional (p : Model X M Y U) (f : Y → ℝ) (a drawArm : Bool)
    (hm : p.MediatorExchangeable) (hy : p.ResponseExchangeable f)
    (hO : p.Overlap a drawArm) :
    p.intervention f a drawArm = functional p.observed f a drawArm := by
  unfold intervention functional
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hPos : 0 < p.potentialMediatorMass x drawArm m
  · obtain ⟨hA,hM⟩ := hO x m hPos
    have hX := hPos.trans_le (p.potentialMediatorMass_le x drawArm m)
    have hMed : p.potentialMediatorMass x drawArm m / baselineMass p.observed x =
        mediatorMass p.observed x drawArm m / armMass p.observed x drawArm :=
      (div_eq_div_iff hX.ne' hA.ne').2 (hm x drawArm m)
    have hY : p.potentialOutcomeMoment f x a m =
        baselineMass p.observed x *
          (recordedMoment p.observed f x a m / mediatorMass p.observed x a m) := by
      rw [← mul_div_assoc]
      exact (eq_div_iff hM.ne').mpr ((hy x a m).trans (mul_comm _ _))
    rw [hMed,hY]
  · have hzero := le_antisymm (le_of_not_gt hPos) (p.potentialMediatorMass_nonneg x drawArm m)
    by_cases hX : baselineMass p.observed x = 0
    · simp [hzero, hX]
    · have hz := hm x drawArm m
      rw [hzero, zero_mul] at hz
      have hM : mediatorMass p.observed x drawArm m = 0 :=
        (mul_eq_zero.mp hz.symm).resolve_right hX
      simp [hzero,hM]

/-- The direct contrast holds the mediator draw at arm zero. -/
noncomputable def direct (p : Model X M Y U) (f : Y → ℝ) : ℝ :=
  p.intervention f true false - p.intervention f false false

/-- The indirect contrast changes the mediator draw at treatment one. -/
noncomputable def indirect (p : Model X M Y U) (f : Y → ℝ) : ℝ :=
  p.intervention f true true - p.intervention f true false

theorem decomposition (p : Model X M Y U) (f : Y → ℝ) :
    p.direct f + p.indirect f = p.intervention f true true - p.intervention f false false := by
  unfold direct indirect
  ring

theorem pointIdentified_intervention (p : Model X M Y U) (f : Y → ℝ) (a drawArm : Bool)
    (hm : p.MediatorExchangeable) (hy : p.ResponseExchangeable f)
    (hO : p.Overlap a drawArm) :
    PointIdentified (fun q : Model X M Y U =>
      q.MediatorExchangeable ∧ q.ResponseExchangeable f ∧ q.Overlap a drawArm)
      observed (fun q => q.intervention f a drawArm) p.observed := by
  refine pointIdentified_of_constant p ⟨hm,hy,hO⟩ rfl
    (t := functional p.observed f a drawArm) ?_
  intro q hq heq
  rw [q.intervention_eq_functional f a drawArm hq.1 hq.2.1 hq.2.2, heq]

end Model
end Econometrics.Causal.InterventionalMediation
