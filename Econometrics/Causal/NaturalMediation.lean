module

public import Econometrics.Causal.InterventionalMediation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Three mediator interventions in a finite response model

To compare with
the independent draw, first expand the outcome at a unit's own mediator into
indicator-weighted potential outcomes. The additional factorization can
involve two different arms even when the observed treatment is randomized.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.InterventionalMediation.Model

variable {X M Y U : Type*} [Fintype X] [Fintype M] [Fintype Y] [Fintype U]

/-- Fix the mediator at m for both treatment arms. -/
def controlledDirect (p : Model X M Y U) (f : Y → ℝ) (m : M) : ℝ :=
  (∑ x, p.potentialOutcomeMoment f x true m) - ∑ x, p.potentialOutcomeMoment f x false m

/-- Use each unit's mediator under b when evaluating its outcome under a
(mediation checks §1). -/
def naturalMean (p : Model X M Y U) (f : Y → ℝ) (a b : Bool) : ℝ :=
  ∑ x, ∑ d, ∑ u, p.mass x d u * f (p.response u a (p.mediator u b))

/-- Hold each unit's control mediator fixed. -/
def naturalDirect (p : Model X M Y U) (f : Y → ℝ) : ℝ :=
  p.naturalMean f true false - p.naturalMean f false false

/-- Change the unit's mediator while holding treatment at one. -/
def naturalIndirect (p : Model X M Y U) (f : Y → ℝ) : ℝ :=
  p.naturalMean f true true - p.naturalMean f true false

/-- Within each stratum factor the joint moment
of the mediator indicator and the potential response. Both sides are weighted
by stratum mass, with totalized division on empty strata. -/
def MeanFactorization (p : Model X M Y U) (f : Y → ℝ) (a b : Bool) : Prop := by
  classical
  exact ∀ x m, (∑ d, ∑ u, if p.mediator u b = m then
    p.mass x d u * f (p.response u a m) else 0) =
    p.potentialMediatorMass x b m / baselineMass p.observed x *
      p.potentialOutcomeMoment f x a m

/-- Factorization suffices for the same-unit and independent-draw means
to agree. No exchangeability with the factual arm is needed for this
comparison of causal quantities. -/
theorem naturalMean_eq_intervention (p : Model X M Y U) (f : Y → ℝ) (a b : Bool)
    (h : p.MeanFactorization f a b) : p.naturalMean f a b = p.intervention f a b := by
  classical
  unfold naturalMean intervention
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold MeanFactorization at h
  simp_rw [← h x]
  rw [Finset.sum_comm (s := Finset.univ (α := M))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := M))]
  simp

/-- Only the three arm pairs in the decomposition are needed.
-/
theorem natural_contrasts (p : Model X M Y U) (f : Y → ℝ)
    (h00 : p.MeanFactorization f false false)
    (h10 : p.MeanFactorization f true false)
    (h11 : p.MeanFactorization f true true) :
    p.naturalDirect f = p.direct f ∧ p.naturalIndirect f = p.indirect f := by
  unfold naturalDirect naturalIndirect direct indirect
  rw [p.naturalMean_eq_intervention f _ _ h00, p.naturalMean_eq_intervention f _ _ h10,
    p.naturalMean_eq_intervention f _ _ h11]
  exact ⟨rfl,rfl⟩

omit [Fintype M] [Fintype Y] in
/-- A mediator-invariant individual treatment contrast makes the fixed and
natural direct effects agree (sufficient condition). -/
theorem controlledDirect_eq_naturalDirect (p : Model X M Y U) (f : Y → ℝ) (m : M)
    (h : ∀ u m', f (p.response u true m) - f (p.response u false m) =
      f (p.response u true m') - f (p.response u false m')) :
    p.controlledDirect f m = p.naturalDirect f := by
  unfold controlledDirect potentialOutcomeMoment naturalDirect naturalMean
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (h u (p.mediator u false))

/-- Identification at a fixed mediator value uses response overlap at
that value for both arms. It requires no mediator exchangeability.
Standardization under response exchangeability. -/
theorem controlledDirect_eq_functional (p : Model X M Y U) (f : Y → ℝ) (m : M)
    (hy : p.ResponseExchangeable f)
    (ho : ∀ x a, 0 < baselineMass p.observed x → 0 < mediatorMass p.observed x a m) :
    p.controlledDirect f m = ∑ x, baselineMass p.observed x *
      (recordedMoment p.observed f x true m / mediatorMass p.observed x true m -
       recordedMoment p.observed f x false m / mediatorMass p.observed x false m) := by
  unfold controlledDirect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : 0 < baselineMass p.observed x
  · have he (a : Bool) : p.potentialOutcomeMoment f x a m =
        baselineMass p.observed x *
          (recordedMoment p.observed f x a m / mediatorMass p.observed x a m) := by
      rw [← mul_div_assoc]
      exact (eq_div_iff (ho x a h).ne').mpr ((hy x a m).trans (mul_comm _ _))
    rw [mul_sub, he, he]
  · rw [p.baselineMass_eq] at h ⊢
    have hz := le_antisymm (le_of_not_gt h)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun u _ => p.nonneg x a u)
    have hm (a : Bool) (u : U) : p.mass x a u = 0 := by
      have hd := (Finset.sum_eq_zero_iff_of_nonneg
        (fun d _ => Finset.sum_nonneg fun v _ => p.nonneg x d v)).mp hz a (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => p.nonneg x a v)).mp hd u (Finset.mem_univ _)
    rw [hz]
    simp [potentialOutcomeMoment, hm]

end Econometrics.Causal.InterventionalMediation.Model
