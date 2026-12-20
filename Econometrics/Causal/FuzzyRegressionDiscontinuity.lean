module

public import Econometrics.Causal.RegressionDiscontinuity
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Population fuzzy regression discontinuity

Eligibility switches at the cutoff. Receipt is a potential response to
eligibility, and outcomes depend on receipt through a fixed response type.
Continuity applies to the eligibility-regime outcome and receipt means.
-/

@[expose] public section

open Filter Set Econometrics.Identification
open scoped BigOperators Topology

namespace Econometrics.Causal.RegressionDiscontinuity

/-- A finite response-type model, with type probabilities indexed by the
running variable. The argument to `outcome` is actual receipt, which encodes
exclusion of eligibility itself from the outcome response. -/
structure FuzzyModel (U : Type*) [Fintype U] where
  support : Set ℝ
  mass : ℝ → U → ℝ
  nonneg : ∀ x u, 0 ≤ mass x u
  normalized : ∀ x, ∑ u, mass x u = 1
  receipt : U → Bool → Bool
  outcome : U → Bool → ℝ

namespace FuzzyModel

variable {U : Type*} [Fintype U]

def MonotoneReceipt (m : FuzzyModel U) : Prop :=
  ∀ u, m.receipt u false = true → m.receipt u true = true

def complier (m : FuzzyModel U) (u : U) : Prop :=
  m.receipt u false = false ∧ m.receipt u true = true

noncomputable def outcomeMean (m : FuzzyModel U) (eligible : Bool) (x : ℝ) : ℝ :=
  ∑ u, m.mass x u * m.outcome u (m.receipt u eligible)

noncomputable def receiptMean (m : FuzzyModel U) (eligible : Bool) (x : ℝ) : ℝ :=
  ∑ u, m.mass x u * (if m.receipt u eligible then 1 else 0)

open Classical in
noncomputable def complierMass (m : FuzzyModel U) (x : ℝ) : ℝ :=
  ∑ u, if m.complier u then m.mass x u else 0

open Classical in
noncomputable def complierContrast (m : FuzzyModel U) (x : ℝ) : ℝ :=
  ∑ u, if m.complier u then m.mass x u * (m.outcome u true - m.outcome u false) else 0

/-- The complier mean is used under a positive complier mass. -/
noncomputable def complierMean (c : ℝ) (m : FuzzyModel U) : ℝ :=
  m.complierContrast c / m.complierMass c

theorem receiptDifference_eq_complierMass (m : FuzzyModel U) (hm : m.MonotoneReceipt) (x : ℝ) :
    m.receiptMean true x - m.receiptMean false x = m.complierMass x := by
  unfold receiptMean complierMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have h := hm u
  cases h₀ : m.receipt u false <;> cases h₁ : m.receipt u true <;>
    simp_all [complier]

theorem outcomeDifference_eq_complierContrast (m : FuzzyModel U) (hm : m.MonotoneReceipt) (x : ℝ) :
    m.outcomeMean true x - m.outcomeMean false x = m.complierContrast x := by
  unfold outcomeMean complierContrast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have h := hm u
  cases h₀ : m.receipt u false <;> cases h₁ : m.receipt u true <;>
    simp_all [complier, mul_sub]

/-- Keep the observed outcome and receipt regressions on the running-variable support. -/
noncomputable def observed (c : ℝ) (m : FuzzyModel U) : Regression × Regression :=
  (.record m.support (fun x => if c ≤ x then m.outcomeMean true x else m.outcomeMean false x),
    .record m.support (fun x => if c ≤ x then m.receiptMean true x else m.receiptMean false x))

structure Admissible (c : ℝ) (m : FuzzyModel U) : Prop where
  support : (observed c m).1.TwoSided c
  outcomeContinuous : ∀ b, ContinuousAt (m.outcomeMean b) c
  receiptContinuous : ∀ b, ContinuousAt (m.receiptMean b) c
  monotone : m.MonotoneReceipt
  firstStage : 0 < m.receiptMean true c - m.receiptMean false c

/-- A Wald contrast exists only when the observed receipt jump is positive. -/
def WaldJump (r : Regression × Regression) (c θ : ℝ) : Prop :=
  ∃ y d : ℝ, r.1.Jump c y ∧ r.2.Jump c d ∧ 0 < d ∧ θ = y / d

theorem waldJump_unique {r : Regression × Regression} {c θ θ' : ℝ}
    (hy : r.1.TwoSided c) (hd : r.2.TwoSided c)
    (h : WaldJump r c θ) (h' : WaldJump r c θ') : θ = θ' := by
  obtain ⟨y,d,hY,hD,_,rfl⟩ := h
  obtain ⟨y',d',hY',hD',_,rfl⟩ := h'
  rw [Regression.jump_unique hy hY hY', Regression.jump_unique hd hD hD']

theorem observed_outcomeJump (c : ℝ) (m : FuzzyModel U)
    (hc : ∀ b, ContinuousAt (m.outcomeMean b) c) :
    (observed c m).1.Jump c (m.outcomeMean true c - m.outcomeMean false c) :=
  Regression.jump_record_switch m.support c _ _ (hc false) (hc true)

theorem observed_receiptJump (c : ℝ) (m : FuzzyModel U)
    (hc : ∀ b, ContinuousAt (m.receiptMean b) c) :
    (observed c m).2.Jump c (m.receiptMean true c - m.receiptMean false c) :=
  Regression.jump_record_switch m.support c _ _ (hc false) (hc true)

/-- The observed Wald jump equals the cutoff mean effect for compliers. -/
theorem observed_waldJump (c : ℝ) (m : FuzzyModel U) (hm : Admissible c m) :
    WaldJump (observed c m) c (complierMean c m) := by
  refine ⟨_,_,observed_outcomeJump c m hm.outcomeContinuous,
    observed_receiptJump c m hm.receiptContinuous,hm.firstStage,?_⟩
  rw [outcomeDifference_eq_complierContrast m hm.monotone,
    receiptDifference_eq_complierMass m hm.monotone, complierMean]

theorem pointIdentified_complierMean (c : ℝ) (m : FuzzyModel U) (hm : Admissible c m) :
    PointIdentified (Admissible (U := U) c) (observed c) (complierMean c) (observed c m) := by
  refine pointIdentified_of_constant m hm rfl (t := complierMean c m) ?_
  intro other hother heq
  have h := observed_waldJump c other hother
  rw [heq] at h
  exact waldJump_unique hm.support hm.support h (observed_waldJump c m hm)

/-- With both sides observed, a zero receipt jump rules out a positive-first-stage Wald contrast. -/
theorem not_waldJump_of_zeroReceipt {r : Regression × Regression} {c θ : ℝ}
    (hs : r.2.TwoSided c) (hz : r.2.Jump c 0) : ¬ WaldJump r c θ := by
  rintro ⟨_,d,_,hd,hpos,_⟩
  exact hpos.ne' (Regression.jump_unique hs hd hz)

end FuzzyModel
end Econometrics.Causal.RegressionDiscontinuity
