module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Binary local average treatment effects

The population has a finite latent type and a randomized binary encouragement. Treatment
receipt and the joint potential outcomes are allowed to depend on encouragement. Under
monotonicity and exclusion, the observed first stage measures the complier share and the
reduced form measures the complier-weighted treatment effect.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.BinaryLATE

/-- Observable joint moments underlying the Wald functional. The outcome and receipt
moments are integrated over each encouragement event before dividing by its probability. -/
structure ObservedMoments where
  assignmentMass : Bool → ℝ
  outcomeMoment : Bool → ℝ
  receiptMoment : Bool → ℝ

namespace ObservedMoments

/-- Conditional outcome mean within an encouragement arm. -/
noncomputable def outcomeMean (obs : ObservedMoments) (z : Bool) : ℝ :=
  obs.outcomeMoment z / obs.assignmentMass z

/-- Conditional mean of the binary receipt indicator within an encouragement arm. -/
noncomputable def receiptMean (obs : ObservedMoments) (z : Bool) : ℝ :=
  obs.receiptMoment z / obs.assignmentMass z

/-- Outcome contrast between the encouraged and unencouraged arms. -/
noncomputable def reducedForm (obs : ObservedMoments) : ℝ :=
  obs.outcomeMean true - obs.outcomeMean false

/-- Receipt contrast between the encouraged and unencouraged arms. -/
noncomputable def firstStage (obs : ObservedMoments) : ℝ :=
  obs.receiptMean true - obs.receiptMean false

/-- The observed Wald ratio. Its causal interpretation requires a positive first stage. -/
noncomputable def wald (obs : ObservedMoments) : ℝ :=
  obs.reducedForm / obs.firstStage

end ObservedMoments

/-- Potential responses on a finite population with independently randomized encouragement.
The full law of a latent type and encouragement is the product of the two mass functions.
The two Boolean inputs to the outcome specify encouragement and receipt, respectively. -/
structure Model (U : Type*) [Fintype U] where
  mass : U → ℝ
  mass_nonneg : ∀ u, 0 ≤ mass u
  mass_sum : (∑ u, mass u) = 1
  encouragementMass : Bool → ℝ
  encouragementMass_nonneg : ∀ z, 0 ≤ encouragementMass z
  encouragementMass_sum : (∑ z, encouragementMass z) = 1
  treatment : U → Bool → Bool
  outcome : U → Bool → Bool → ℝ

/-- Numeric encoding of binary treatment receipt. -/
def receiptValue (d : Bool) : ℝ :=
  if d then 1 else 0

namespace Model

variable {U : Type*} [Fintype U]

/-- Full joint mass of latent type and encouragement. -/
def jointMass (m : Model U) (u : U) (z : Bool) : ℝ :=
  m.encouragementMass z * m.mass u

theorem jointMass_nonneg (m : Model U) (u : U) (z : Bool) : 0 ≤ m.jointMass u z :=
  mul_nonneg (m.encouragementMass_nonneg z) (m.mass_nonneg u)

theorem jointMass_sum (m : Model U) : (∑ z, ∑ u, m.jointMass u z) = 1 := by
  simp only [jointMass, ← Finset.mul_sum, m.mass_sum, mul_one, m.encouragementMass_sum]

/-- Outcome under the receipt induced by each encouragement value. -/
def naturalOutcome (m : Model U) (u : U) (z : Bool) : ℝ :=
  m.outcome u z (m.treatment u z)

/-- The observable moments induced by consistency and the full probability law. -/
def observedMoments (m : Model U) : ObservedMoments where
  assignmentMass z := ∑ u, m.jointMass u z
  outcomeMoment z := ∑ u, m.jointMass u z * m.naturalOutcome u z
  receiptMoment z := ∑ u, m.jointMass u z * receiptValue (m.treatment u z)

/-- Both encouragement arms have positive assignment mass. -/
def PositiveEncouragement (m : Model U) : Prop :=
  ∀ z, 0 < m.encouragementMass z

/-- A participant who takes treatment when unencouraged also takes it when encouraged. -/
def Monotone (m : Model U) : Prop :=
  ∀ u, m.treatment u false = true → m.treatment u true = true

/-- Encouragement has no direct effect on the outcome when receipt is fixed. -/
def Exclusion (m : Model U) : Prop :=
  ∀ u d, m.outcome u true d = m.outcome u false d

/-- Compliers are exactly the latent types with receipt under encouragement and no receipt
without encouragement. -/
def complierEvent (m : Model U) : Set U :=
  {u | m.treatment u true = true ∧ m.treatment u false = false}

@[simp]
theorem mem_complierEvent (m : Model U) (u : U) :
    u ∈ m.complierEvent ↔ m.treatment u true = true ∧ m.treatment u false = false :=
  Iff.rfl

/-- Latent probability mass assigned to a type if it is a complier. -/
def complierWeight (m : Model U) (u : U) : ℝ :=
  if m.treatment u true = true ∧ m.treatment u false = false then m.mass u else 0

/-- The probability of the complier event. -/
def complierMass (m : Model U) : ℝ :=
  ∑ u, m.complierWeight u

/-- Unnormalized complier treatment effect. Encouragement is held fixed at false in both
potential outcomes. Under exclusion the choice of fixed encouragement is immaterial. -/
def complierMoment (m : Model U) : ℝ :=
  ∑ u, m.complierWeight u * (m.outcome u false true - m.outcome u false false)

/-- The treatment-receipt effect averaged within the complier population. -/
noncomputable def complierMean (m : Model U) : ℝ :=
  m.complierMoment / m.complierMass

@[simp]
theorem observed_assignmentMass (m : Model U) (z : Bool) :
    m.observedMoments.assignmentMass z = m.encouragementMass z := by
  simp [observedMoments, jointMass, ← Finset.mul_sum, m.mass_sum]

/-- Randomization gives the encouragement-specific outcome mean by averaging the potential
assignment outcome over the common latent population. -/
theorem observed_outcomeMean (m : Model U) (hpos : m.PositiveEncouragement) (z : Bool) :
    m.observedMoments.outcomeMean z = ∑ u, m.mass u * m.naturalOutcome u z := by
  simp only [ObservedMoments.outcomeMean, observed_assignmentMass]
  change (∑ u, m.jointMass u z * m.naturalOutcome u z) / m.encouragementMass z = _
  rw [show (∑ u, m.jointMass u z * m.naturalOutcome u z) =
      m.encouragementMass z * ∑ u, m.mass u * m.naturalOutcome u z by
    simp only [jointMass, mul_assoc, Finset.mul_sum]]
  exact mul_div_cancel_left₀ _ (hpos z).ne'

/-- Randomization gives the encouragement-specific receipt mean by averaging the potential
receipt indicator over the common latent population. -/
theorem observed_receiptMean (m : Model U) (hpos : m.PositiveEncouragement) (z : Bool) :
    m.observedMoments.receiptMean z = ∑ u, m.mass u * receiptValue (m.treatment u z) := by
  simp only [ObservedMoments.receiptMean, observed_assignmentMass]
  change (∑ u, m.jointMass u z * receiptValue (m.treatment u z)) / m.encouragementMass z = _
  rw [show (∑ u, m.jointMass u z * receiptValue (m.treatment u z)) =
      m.encouragementMass z * ∑ u, m.mass u * receiptValue (m.treatment u z) by
    simp only [jointMass, mul_assoc, Finset.mul_sum]]
  exact mul_div_cancel_left₀ _ (hpos z).ne'

/-- In a randomized monotone model the observed first stage equals the complier share. -/
theorem firstStage_eq_complierMass (m : Model U)
    (hpos : m.PositiveEncouragement) (hmono : m.Monotone) :
    m.observedMoments.firstStage = m.complierMass := by
  unfold ObservedMoments.firstStage complierMass
  rw [m.observed_receiptMean hpos, m.observed_receiptMean hpos, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu := hmono u
  cases h₀ : m.treatment u false <;> cases h₁ : m.treatment u true <;>
    simp [receiptValue, complierWeight, h₀, h₁] at hu ⊢

/-- With exclusion, only compliers contribute to the outcome contrast. Their term is a
treatment contrast at fixed encouragement. -/
theorem reducedForm_eq_complierMoment (m : Model U) (hpos : m.PositiveEncouragement)
    (hmono : m.Monotone) (hexcl : m.Exclusion) :
    m.observedMoments.reducedForm = m.complierMoment := by
  unfold ObservedMoments.reducedForm complierMoment
  rw [m.observed_outcomeMean hpos, m.observed_outcomeMean hpos, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_sub]
  have hu := hmono u
  cases h₀ : m.treatment u false <;> cases h₁ : m.treatment u true <;>
    simp [naturalOutcome, complierWeight, h₀, h₁, hexcl u] at hu ⊢

theorem firstStage_pos_iff_complierMass_pos (m : Model U)
    (hpos : m.PositiveEncouragement) (hmono : m.Monotone) :
    0 < m.observedMoments.firstStage ↔ 0 < m.complierMass := by
  rw [m.firstStage_eq_complierMass hpos hmono]

/-- With a positive complier share, the observed Wald ratio is the complier mean effect. -/
theorem wald_eq_complierMean (m : Model U) (hpos : m.PositiveEncouragement)
    (hmono : m.Monotone) (hexcl : m.Exclusion) (hc : 0 < m.complierMass) :
    m.observedMoments.wald = m.complierMean := by
  have hfirst : m.observedMoments.firstStage ≠ 0 :=
    ((m.firstStage_pos_iff_complierMass_pos hpos hmono).2 hc).ne'
  unfold ObservedMoments.wald complierMean
  apply (div_eq_iff hfirst).2
  rw [m.firstStage_eq_complierMass hpos hmono, m.reducedForm_eq_complierMoment hpos hmono hexcl,
    div_mul_cancel₀ _ hc.ne']

/-- Admissibility for the positive-first-stage binary LATE identification result. -/
def Admissible (m : Model U) : Prop :=
  m.PositiveEncouragement ∧ m.Monotone ∧ m.Exclusion ∧ 0 < m.complierMass

/-- The complier average treatment effect is point identified at the observed moments of any
admissible model. That model supplies a witness that the observed moments are attainable. -/
theorem pointIdentified_complierMean (m : Model U) (hpos : m.PositiveEncouragement)
    (hmono : m.Monotone) (hexcl : m.Exclusion) (hc : 0 < m.complierMass) :
    Identification.PointIdentified (Admissible : Model U → Prop) observedMoments complierMean
      m.observedMoments := by
  refine Identification.pointIdentified_of_constant m ⟨hpos, hmono, hexcl, hc⟩ rfl
    (t := m.observedMoments.wald) ?_
  intro m' h' hObs
  obtain ⟨hpos', hmono', hexcl', hc'⟩ := h'
  rw [← m'.wald_eq_complierMean hpos' hmono' hexcl' hc', hObs]

end Model

end Econometrics.Causal.BinaryLATE
