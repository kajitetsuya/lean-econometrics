module

public import Econometrics.Causal.BinaryIVBounds
public import Econometrics.Identification.Composition
public import Econometrics.Identification.SharpBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Binary IV transport with one unobserved share

Uses the binary IV response law in BinaryIVBounds.
Conditional cells use the same population in both arms, consistency and exclusion.
For a randomized interpretation use Encouragement.conditionalTable_eq_observed
(BinaryIVBounds). We specialize to D(0) = Y(0) = 0 almost surely.
The pair D(1), Y(1) can be dependent. The table alone need not determine the ATE.
-/

@[expose] public section

open Econometrics.Causal.BinaryIVBounds

namespace Econometrics.Identification.ResponseTransport

/-- R restricts the mass of never-takers with zero treated outcome. -/
def Law (R : ℝ → Prop) (m : Mass) : Prop :=
  Simplex m ∧ (∀ d y u, m (true, d, y, u) = 0) ∧
    (∀ d u, m (false, d, true, u) = 0) ∧ R (m (false, false, false, false))

/-- Exact observed cell restrictions before imposing R. -/
def Valid (p : Table) : Prop :=
  p false false false = 1 ∧ p false false true = 0 ∧
  p false true false = 0 ∧ p false true true = 0 ∧ p true false true = 0 ∧
  0 ≤ p true false false ∧ 0 ≤ p true true false ∧ 0 ≤ p true true true ∧
  p true false false + p true true false + p true true true = 1

/-- The second coordinate is P(D(1)=0,Y(1)=1), unobserved. -/
def Compatible (R : ℝ → Prop) (q : Table × ℝ) : Prop :=
  Valid q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ q.1 true false false ∧ R (q.1 true false false - q.2)

/-- Complier successes plus never-taker successes under treatment. -/
def effect (q : Table × ℝ) : ℝ := q.1 true true true + q.2

/-- Split the untreated cell in the encouragement arm. -/
def reconstruct (q : Table × ℝ) : Mass
  | (false, true, false, y) => q.1 true true y
  | (false, false, false, true) => q.2
  | (false, false, false, false) => q.1 true false false - q.2
  | _ => 0

variable {R : ℝ → Prop}

/-- Project a law and retain the missing share, preserving its ATE. -/
theorem forward {m : Mass} (h : Law R m) :
    Compatible R (observed m, m (false, false, false, true)) ∧
    effect (observed m, m (false, false, false, true)) = ate m := by
  obtain ⟨⟨hn, ht⟩, hd, hy, hr⟩ := h
  simp [Fintype.sum_prod_type, hd, hy] at ht
  have ha := hn (false, false, false, false)
  have hb := hn (false, false, false, true)
  have hc := hn (false, true, false, false)
  have he := hn (false, true, false, true)
  simp [Compatible, Valid, effect, observed, ate, receipt, outcome, binaryValue,
    Fintype.sum_prod_type, hd, hy, hr, ha, hb, hc, he, ht]
  constructor <;> linarith

/-- Every compatible completion is realized by a single response law. -/
theorem backward {q : Table × ℝ} (h : Compatible R q) :
    Law R (reconstruct q) ∧ observed (reconstruct q) = q.1 ∧ ate (reconstruct q) = effect q := by
  obtain ⟨⟨h0, h1, h2, h3, h4, ha, hc, he, ht⟩, hb, hle, hr⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, fun _ _ _ => rfl, ?_, hr⟩, ?_, ?_⟩
  · rintro ⟨d, c, y, u⟩
    cases d <;> cases c <;> cases y <;> cases u <;>
      simp [reconstruct, hb, hc, he, sub_nonneg.mpr hle]
  · simp [Fintype.sum_prod_type, reconstruct]
    linarith
  · intro d u
    cases d <;> rfl
  · funext z d y
    cases z <;> cases d <;> cases y <;>
      simp [observed, receipt, outcome, reconstruct, Fintype.sum_prod_type,
        h0, h1, h2, h3, h4]
    linarith
  · simp [ate, binaryValue, outcome, reconstruct, effect, Fintype.sum_prod_type]

/-- Equality holds even on empty fibers and for nonclosed restrictions. -/
theorem transport (R : ℝ → Prop) (p : Table) :
    identifiedSet (Law R) observed ate p =
      identifiedSet (Compatible R) Prod.fst effect p := by
  apply identifiedSet_eq_of_realize
  · intro m hm hp
    exact ⟨_, (forward hm).1, hp, (forward hm).2⟩
  · intro q hq hp
    obtain ⟨hm, ho, ht⟩ := backward hq
    exact ⟨_, hm, ho.trans hp, ht⟩

/-- Sharp interval with a strict mass restriction. -/
theorem positive_interval {p : Table} (hp : Valid p) :
    identifiedSet (Law (0 < ·)) observed ate p =
      Set.Ico (p true true true) (p true true true + p true false false) := by
  rw [transport]
  ext a
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨⟨q, b⟩, ⟨_, hb, _, hr⟩, rfl, rfl⟩
    exact ⟨le_add_of_nonneg_right hb, add_lt_add_right (sub_pos.mp hr) _⟩
  · rintro ⟨hl, hu⟩
    have h : a - p true true true < p true false false := by linarith
    exact ⟨(p, a - p true true true), ⟨hp, sub_nonneg.mpr hl, h.le, sub_pos.mpr h⟩,
      rfl, add_sub_cancel _ _⟩

/-- A positive never-taker share makes the supremum approachable
but unattainable. Forgetting strict positivity adds at least the supremum. -/
theorem lost_restriction {p : Table} (hp : Valid p) (hn : 0 < p true false false) :
    let S := identifiedSet (Law (0 < ·)) observed ate p
    let u := p true true true + p true false false
    S ⊂ identifiedSet (Compatible (fun _ => True)) Prod.fst effect p ∧
      u ∉ S ∧ (∀ ε : ℝ, 0 < ε → ∃ a ∈ S, u - ε < a) := by
  dsimp only
  rw [positive_interval hp]
  have hu := isLUB_Ico (lt_add_of_pos_right (p true true true) hn)
  refine ⟨⟨?_, ?_⟩, fun h => lt_irrefl _ h.2, (isLUB_iff_approx hu.1).mp hu⟩
  · rw [← positive_interval hp, transport]
    apply identifiedSet_subset_of_realize
    rintro q ⟨hq, hb, hl, _⟩ he
    exact ⟨q, ⟨hq, hb, hl, trivial⟩, he, rfl⟩
  · intro h
    have he := h (mem_identifiedSet.mpr
      ⟨(p, p true false false), ⟨hp, hn.le, le_rfl, trivial⟩, rfl, rfl⟩)
    exact lt_irrefl _ he.2

end Econometrics.Identification.ResponseTransport
