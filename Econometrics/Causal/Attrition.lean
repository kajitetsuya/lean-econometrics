module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Attrition with explicitly missing outcomes
-/

@[expose] public section

open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.Attrition

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Full probability mass over baseline covariates, response status and outcome. -/
structure Model (X Y : Type*) [Fintype X] [Fintype Y] where
  mass : X → Bool → Y → ℝ
  nonneg : ∀ x r y, 0 ≤ mass x r y
  normalized : (∑ x, ∑ r, ∑ y, mass x r y) = 1

namespace Model

/-- A missing outcome is an observable record without an outcome value. -/
def observed (p : Model X Y) (x : X) : Option Y → ℝ
  | none => ∑ y, p.mass x false y
  | some y => p.mass x true y

def responseMass (obs : X → Option Y → ℝ) (x : X) : ℝ := ∑ y, obs x (some y)

def stratumMass (obs : X → Option Y → ℝ) (x : X) : ℝ := obs x none + responseMass obs x

def recordedMoment (obs : X → Option Y → ℝ) (f : Y → ℝ) (x : X) : ℝ :=
  ∑ y, obs x (some y) * f y

def stratumMoment (p : Model X Y) (f : Y → ℝ) (x : X) : ℝ :=
  ∑ r, ∑ y, p.mass x r y * f y

def fullMean (p : Model X Y) (f : Y → ℝ) : ℝ := ∑ x, p.stratumMoment f x

/-- The mean among responders equals the full-data conditional mean whenever
the responder cell has positive mass. -/
def MeanIndependent (p : Model X Y) (f : Y → ℝ) : Prop :=
  ∀ x, p.stratumMoment f x * responseMass p.observed x =
    recordedMoment p.observed f x * stratumMass p.observed x

def PositiveResponse (p : Model X Y) : Prop :=
  ∀ x, 0 < stratumMass p.observed x → 0 < responseMass p.observed x

theorem stratumMass_eq (p : Model X Y) (x : X) :
    stratumMass p.observed x = ∑ r, ∑ y, p.mass x r y := by
  simp [stratumMass, responseMass, observed, add_comm]

theorem stratumMass_nonneg (p : Model X Y) (x : X) : 0 ≤ stratumMass p.observed x := by
  rw [p.stratumMass_eq]
  exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun y _ => p.nonneg x r y

/-- Only a recorded outcome is scored by inverse response probability. -/
noncomputable def ipwScore (obs : X → Option Y → ℝ) (f : Y → ℝ) (x : X) : Option Y → ℝ
  | none => 0
  | some y => f y / (responseMass obs x / stratumMass obs x)

noncomputable def ipwMean (obs : X → Option Y → ℝ) (f : Y → ℝ) : ℝ :=
  ∑ x, ∑ o, obs x o * ipwScore obs f x o

omit [Fintype X] in
theorem sum_ipwScore (obs : X → Option Y → ℝ) (f : Y → ℝ) (x : X) :
    (∑ o, obs x o * ipwScore obs f x o) =
      recordedMoment obs f x * stratumMass obs x / responseMass obs x := by
  simp only [Fintype.sum_option, ipwScore, mul_zero, zero_add,
    div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, ← Finset.sum_mul, recordedMoment]

/-- Under mean independence and positive response, weighting the recorded outcomes
recovers the full-data mean. -/
theorem fullMean_eq_ipw (p : Model X Y) (f : Y → ℝ)
    (hM : p.MeanIndependent f) (hP : p.PositiveResponse) :
    p.fullMean f = ipwMean p.observed f := by
  unfold fullMean ipwMean
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_ipwScore]
  by_cases hx : 0 < stratumMass p.observed x
  · exact (eq_div_iff (hP x hx).ne').2 (hM x)
  · have hz := le_antisymm (le_of_not_gt hx) (p.stratumMass_nonneg x)
    have hZero (r : Bool) (y : Y) : p.mass x r y = 0 := by
      classical
      apply le_antisymm _ (p.nonneg x r y)
      rw [← hz, p.stratumMass_eq]
      calc
        _ ≤ ∑ j, p.mass x r j :=
          Finset.single_le_sum (fun i _ => p.nonneg x r i) (Finset.mem_univ y)
        _ ≤ _ := Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg fun i _ => p.nonneg x a i) (Finset.mem_univ r)
    simp [stratumMoment, hz, hZero]

theorem pointIdentified_fullMean (p : Model X Y) (f : Y → ℝ)
    (hM : p.MeanIndependent f) (hP : p.PositiveResponse) :
    PointIdentified (fun q : Model X Y => q.MeanIndependent f ∧ q.PositiveResponse)
      observed (fun q => q.fullMean f) p.observed := by
  refine pointIdentified_of_constant p ⟨hM,hP⟩ rfl (t := ipwMean p.observed f) ?_
  intro q hq heq
  rw [q.fullMean_eq_ipw f hq.1 hq.2, heq]

end Model

section Bounds

/-- The mean of a binary outcome, scored as zero and one. -/
def binaryMean (p : Model X Bool) : ℝ :=
  ∑ x, (p.mass x false true + p.mass x true true)

/-- The endpoints of the unrestricted attrition interval for a binary outcome. -/
def lower (obs : X → Option Bool → ℝ) : ℝ := ∑ x, obs x (some true)
def upper (obs : X → Option Bool → ℝ) : ℝ := ∑ x, (obs x (some true) + obs x none)

theorem binaryMean_bounds (p : Model X Bool) :
    binaryMean p ∈ Set.Icc (lower p.observed) (upper p.observed) := by
  constructor
  · apply Finset.sum_le_sum
    intro x _
    exact le_add_of_nonneg_left (p.nonneg x false true)
  · apply Finset.sum_le_sum
    intro x _
    simp only [Model.observed, Fintype.sum_bool]
    linarith [p.nonneg x false false]

/-- Every point in the binary attrition interval is attained by splitting each
missing stratum in the same proportion. -/
theorem identifiedSet_binaryMean (p : Model X Bool) :
    identifiedSet (fun _ : Model X Bool => True) Model.observed binaryMean p.observed =
      Set.Icc (lower p.observed) (upper p.observed) := by
  classical
  ext t
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨q, _, hobs, rfl⟩
    exact hobs ▸ binaryMean_bounds q
  · intro ht
    let L := lower p.observed
    let H := upper p.observed
    have hLH : L ≤ H := ht.1.trans ht.2
    by_cases h : L = H
    · have hp := binaryMean_bounds p
      have h₁ : L ≤ t := ht.1
      have h₂ : t ≤ H := ht.2
      have h₃ : L ≤ binaryMean p := hp.1
      have h₄ : binaryMean p ≤ H := hp.2
      rw [← h] at h₂ h₄
      exact ⟨p,trivial,rfl,le_antisymm (h₄.trans h₁) (h₂.trans h₃)⟩
    let w := (t - L) / (H - L)
    have hd : 0 < H - L := sub_pos.mpr (lt_of_le_of_ne hLH h)
    have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.2 ht.1) hd.le
    have hw1 : w ≤ 1 := (div_le_iff₀ hd).2 (by linarith [ht.2])
    have hmiss (x : X) : 0 ≤ p.observed x none :=
      Finset.sum_nonneg fun y _ => p.nonneg x false y
    let q : Model X Bool :=
      { mass := fun x r y => if r then p.mass x true y
          else (if y then w else 1 - w) * p.observed x none
        nonneg := by
          intro x r y
          cases r
          · cases y
            · exact mul_nonneg (sub_nonneg.2 hw1) (hmiss x)
            · exact mul_nonneg hw0 (hmiss x)
          · exact p.nonneg x true y
        normalized := by
          have hsum (x : X) : (∑ r : Bool, ∑ y : Bool, if r then p.mass x true y
              else (if y then w else 1 - w) * p.observed x none) =
                ∑ r, ∑ y, p.mass x r y := by
            simp [Model.observed]
            ring
          simp_rw [hsum]
          exact p.normalized }
    refine ⟨q,trivial,?_ ,?_⟩
    · funext x o
      cases o with
      | none =>
          change (∑ y : Bool, (if y then w else 1 - w) * p.observed x none) = _
          simp
          ring
      | some y => rfl
    · change (∑ x, (w * p.observed x none + p.mass x true true)) = t
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hu : H - L = ∑ x, p.observed x none := by
        unfold H L upper lower
        simp only [Finset.sum_add_distrib]
        ring
      rw [← hu]
      change w * (H - L) + L = t
      unfold w
      rw [div_mul_cancel₀ _ hd.ne']
      ring

end Bounds
end Econometrics.Causal.Attrition
