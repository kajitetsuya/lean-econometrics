module

import Econometrics.Identification.SharpBounds

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp binary IV bounds from a finite linear program

Each type specifies both treatment receipts and both treatment potential outcomes.
The conditional observed cells and the ATE are linear in the type probabilities.
The feasible polytope is closed under mixtures, and both endpoint programs attain
their optima.
-/

@[expose] public section

open scoped BigOperators
open Econometrics.Identification

namespace Econometrics.Causal.BinaryIVBounds

/-- The coordinates are D(0), D(1), Y(0), and Y(1), in that order. -/
abbrev ResponseType := Bool × Bool × Bool × Bool

abbrev Mass := ResponseType → ℝ
abbrev Table := Bool → Bool → Bool → ℝ

theorem card_responseType : Fintype.card ResponseType = 16 := by decide

def receipt (t : ResponseType) (z : Bool) : Bool :=
  if z then t.2.1 else t.1

def outcome (t : ResponseType) (d : Bool) : Bool :=
  if d then t.2.2.2 else t.2.2.1

def binaryValue (y : Bool) : ℝ :=
  if y then 1 else 0

/-- The simplex of all unrestricted response-type probabilities. -/
def Simplex (m : Mass) : Prop :=
  (∀ t, 0 ≤ m t) ∧ (∑ t, m t) = 1

/-- The conditional cell table implied by consistency and treatment-only outcomes.
The indices of the table are encouragement, received treatment, and observed outcome. -/
def observed (m : Mass) : Table :=
  fun z d y => ∑ t, if receipt t z = d ∧ outcome t (receipt t z) = y then m t else 0

/-- The LP objective, the average difference between treated and control potential outcomes. -/
def ate (m : Mass) : ℝ :=
  ∑ t, m t * (binaryValue (outcome t true) - binaryValue (outcome t false))

/-- A randomized binary encouragement law gives positive mass to each arm. -/
structure Encouragement where
  mass : Bool → ℝ
  mass_pos : ∀ z, 0 < mass z
  mass_sum : ∑ z, mass z = 1

namespace Encouragement

/-- Joint mass under independent randomization of encouragement and latent type. -/
def jointMass (e : Encouragement) (m : Mass) (t : ResponseType) (z : Bool) : ℝ :=
  e.mass z * m t

theorem jointMass_nonneg (e : Encouragement) (m : Mass) (hm : Simplex m)
    (t : ResponseType) (z : Bool) : 0 ≤ e.jointMass m t z :=
  mul_nonneg (e.mass_pos z).le (hm.1 t)

theorem jointMass_sum (e : Encouragement) (m : Mass) (hm : Simplex m) :
    (∑ z, ∑ t, e.jointMass m t z) = 1 := by
  simp only [jointMass, ← Finset.mul_sum, hm.2, mul_one, e.mass_sum]

/-- The actual joint observed mass of an encouragement, receipt and outcome cell. -/
def jointCell (e : Encouragement) (m : Mass) (z d y : Bool) : ℝ :=
  ∑ t, if receipt t z = d ∧ outcome t (receipt t z) = y then e.jointMass m t z else 0

/-- The conditional observed law uses the actual encouragement marginal as denominator. -/
noncomputable def conditionalTable (e : Encouragement) (m : Mass) : Table :=
  fun z d y => e.jointCell m z d y / ∑ t, e.jointMass m t z

theorem conditionalTable_eq_observed (e : Encouragement) (m : Mass) (hm : Simplex m) :
    e.conditionalTable m = observed m := by
  funext z d y
  have hmarg : (∑ t, e.jointMass m t z) = e.mass z := by
    simp only [jointMass, ← Finset.mul_sum, hm.2, mul_one]
  have hcell : e.jointCell m z d y = e.mass z * observed m z d y := by
    unfold jointCell observed
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp_all [jointMass]
  unfold conditionalTable
  rw [hmarg, hcell, mul_div_cancel_left₀ _ (e.mass_pos z).ne']

end Encouragement

/-- Linear constraints match all eight observable cells on the probability simplex. -/
def feasiblePolytope (p : Table) : Set Mass :=
  {m | Simplex m ∧ observed m = p}

theorem continuous_observed : Continuous observed := by
  apply continuous_pi
  intro z
  apply continuous_pi
  intro d
  apply continuous_pi
  intro y
  unfold observed
  apply continuous_finsetSum
  intro t _
  split
  · exact continuous_apply t
  · exact continuous_const

theorem continuous_ate : Continuous ate := by
  unfold ate
  exact continuous_finsetSum _ fun t _ => (continuous_apply t).mul continuous_const

private theorem isClosed_simplex : IsClosed {m : Mass | Simplex m} := by
  have heq : {m : Mass | Simplex m} =
      Set.Ici (0 : Mass) ∩ {m : Mass | (∑ t, m t) = 1} := rfl
  have hsum : Continuous fun m : Mass => ∑ t, m t :=
    continuous_finsetSum _ fun t _ => continuous_apply t
  rw [heq]
  exact isClosed_Ici.inter (isClosed_eq hsum continuous_const)

theorem isCompact_feasiblePolytope (p : Table) : IsCompact (feasiblePolytope p) := by
  have hc : IsClosed (feasiblePolytope p) :=
    isClosed_simplex.inter (isClosed_eq continuous_observed continuous_const)
  refine (isCompact_Icc : IsCompact (Set.Icc (0 : Mass) 1)).of_isClosed_subset hc ?_
  intro m hm
  have hs : Simplex m := hm.1
  refine ⟨hs.1, fun t => ?_⟩
  have hle : m t ≤ ∑ u, m u :=
    Finset.single_le_sum (fun u _ => hs.1 u) (Finset.mem_univ t)
  rwa [hs.2] at hle

theorem exists_minimizer (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) :
    ∃ m ∈ feasiblePolytope p, ∀ m' ∈ feasiblePolytope p, ate m ≤ ate m' :=
  (isCompact_feasiblePolytope p).exists_isMinOn hFeasible continuous_ate.continuousOn

theorem exists_maximizer (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) :
    ∃ m ∈ feasiblePolytope p, ∀ m' ∈ feasiblePolytope p, ate m' ≤ ate m :=
  (isCompact_feasiblePolytope p).exists_isMaxOn hFeasible continuous_ate.continuousOn

/-- Minimum ATE objective over the feasible type-mass simplex. -/
noncomputable def lower (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) : ℝ :=
  ate (Classical.choose (exists_minimizer p hFeasible))

/-- Maximum ATE objective over the feasible type-mass simplex. -/
noncomputable def upper (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) : ℝ :=
  ate (Classical.choose (exists_maximizer p hFeasible))

theorem lower_attained (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) :
    ∃ m ∈ feasiblePolytope p, ate m = lower p hFeasible :=
  ⟨_, (Classical.choose_spec (exists_minimizer p hFeasible)).1, rfl⟩

theorem upper_attained (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) :
    ∃ m ∈ feasiblePolytope p, ate m = upper p hFeasible :=
  ⟨_, (Classical.choose_spec (exists_maximizer p hFeasible)).1, rfl⟩

theorem lower_le_ate (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) {m : Mass}
    (hm : m ∈ feasiblePolytope p) : lower p hFeasible ≤ ate m :=
  (Classical.choose_spec (exists_minimizer p hFeasible)).2 m hm

theorem ate_le_upper (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) {m : Mass}
    (hm : m ∈ feasiblePolytope p) : ate m ≤ upper p hFeasible :=
  (Classical.choose_spec (exists_maximizer p hFeasible)).2 m hm

/-- A mixture of two type distributions. -/
def mix (a b : Mass) (r : ℝ) : Mass :=
  fun t => (1 - r) * a t + r * b t

theorem ate_mix (a b : Mass) (r : ℝ) : ate (mix a b r) = (1 - r) * ate a + r * ate b := by
  simp only [ate, mix, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem observed_mix_cell (a b : Mass) (r : ℝ) (z d y : Bool) :
    observed (mix a b r) z d y = (1 - r) * observed a z d y + r * observed b z d y := by
  unfold observed
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : receipt t z = d ∧ outcome t (receipt t z) = y
  · simp only [ite_eq_left h, mix]
  · simp only [ite_eq_right h, mul_zero, add_zero]

theorem mix_mem_feasiblePolytope {p : Table} {a b : Mass}
    (ha : a ∈ feasiblePolytope p) (hb : b ∈ feasiblePolytope p) {r : ℝ}
    (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : mix a b r ∈ feasiblePolytope p := by
  obtain ⟨⟨ha₀, ha₁⟩, haObs⟩ := ha
  obtain ⟨⟨hb₀, hb₁⟩, hbObs⟩ := hb
  refine ⟨⟨fun t => add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (ha₀ t))
    (mul_nonneg h₀ (hb₀ t)), ?_⟩, ?_⟩
  · simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, ha₁, hb₁, mul_one]
    ring
  · funext z d y
    rw [observed_mix_cell, haObs, hbObs]
    ring

/-- The complete sharp ATE identified set is the interval between the two attained LP optima. -/
theorem identifiedSet_eq_Icc (p : Table) (hFeasible : (feasiblePolytope p).Nonempty) :
    identifiedSet Simplex observed ate p = Set.Icc (lower p hFeasible) (upper p hFeasible) := by
  apply eq_Icc_of_attained
  · apply ordConnected_of_mix
    intro x hx y hy r hr hr'
    obtain ⟨a, ha, ho, rfl⟩ := mem_identifiedSet.mp hx
    obtain ⟨b, hb, hp, rfl⟩ := mem_identifiedSet.mp hy
    have hm := mix_mem_feasiblePolytope (p := p) (a := a) (b := b) ⟨ha, ho⟩ ⟨hb, hp⟩ hr hr'
    exact mem_identifiedSet.mpr ⟨_, hm.1, hm.2, ate_mix a b r⟩
  · obtain ⟨m, hm, hv⟩ := lower_attained p hFeasible
    refine ⟨mem_identifiedSet.mpr ⟨m, hm.1, hm.2, hv⟩, ?_⟩
    intro x hx
    obtain ⟨a, ha, ho, rfl⟩ := mem_identifiedSet.mp hx
    exact lower_le_ate p hFeasible ⟨ha, ho⟩
  · obtain ⟨m, hm, hv⟩ := upper_attained p hFeasible
    refine ⟨mem_identifiedSet.mpr ⟨m, hm.1, hm.2, hv⟩, ?_⟩
    intro x hx
    obtain ⟨a, ha, ho, rfl⟩ := mem_identifiedSet.mp hx
    exact ate_le_upper p hFeasible ⟨ha, ho⟩

/-- An incompatible observed table admits no ATE value. -/
theorem identifiedSet_eq_empty_of_incompatible (p : Table)
    (hIncompatible : ¬ (feasiblePolytope p).Nonempty) :
    identifiedSet Simplex observed ate p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨m, hs, ho, _⟩ := mem_identifiedSet.mp hx
  exact hIncompatible ⟨m, hs, ho⟩

/-- The LP identified set agrees with the identified set under the randomized experiment's
actual conditional table, for any positive encouragement law. -/
theorem identifiedSet_conditionalTable (e : Encouragement) (p : Table) :
    identifiedSet Simplex e.conditionalTable ate p = identifiedSet Simplex observed ate p :=
  identifiedSet_congr_observe Simplex ate p e.conditionalTable_eq_observed

theorem identifiedSet_conditionalTable_eq_Icc (e : Encouragement) (p : Table)
    (hFeasible : (feasiblePolytope p).Nonempty) :
    identifiedSet Simplex e.conditionalTable ate p =
      Set.Icc (lower p hFeasible) (upper p hFeasible) :=
  (identifiedSet_conditionalTable e p).trans (identifiedSet_eq_Icc p hFeasible)

end Econometrics.Causal.BinaryIVBounds
