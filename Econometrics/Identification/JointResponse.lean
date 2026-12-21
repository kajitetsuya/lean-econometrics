module

public import Econometrics.Identification.ResponseTransport
import Mathlib.Data.Fintype.BigOperators


/-!
# Joint identification of ATE and never-taker successes

Local derivation for MathEconLib issue #914, comment 7895816167.
BinaryIVBounds, lines 33–61, supplies the unrestricted structural laws.
ResponseTransport, lines 20–85, supplies a completion by one missing mass.
-/

@[expose] public section

open Econometrics.Causal.BinaryIVBounds
open Econometrics.Identification.ResponseTransport

namespace Econometrics.Identification.JointResponse

/-- Population mass with D(0) = D(1) = 0 and Y(1) = 1, summing over Y(0). -/
def share (m : Mass) : ℝ := ∑ y : Bool, m (false, false, y, true)

/-- Both coordinates must use the same response law. -/
def joint (m : Mass) : ℝ × ℝ := (ate m, share m)

/-- Issue #914, comment 7895816167. The control row forces the support restrictions. -/
theorem law_of_valid {p : Table} (hp : Valid p) {m : Mass} (hm : Simplex m)
    (ho : observed m = p) : Law (fun _ => True) m := by
  have empty (d y : Bool) (h : p false d y = 0) (t : ResponseType)
      (hd : receipt t false = d) (hy : outcome t (receipt t false) = y) : m t = 0 := by
    rw [← ho] at h
    unfold observed at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (by
      intro u _
      split
      · exact hm.1 u
      · exact le_rfl)).mp h t (Finset.mem_univ _)
    rwa [ite_eq_left ⟨hd, hy⟩] at hz
  refine ⟨hm, ?_, ?_, trivial⟩
  · intro d y u
    cases u
    · exact empty true false hp.2.2.1 _ rfl rfl
    · exact empty true true hp.2.2.2.1 _ rfl rfl
  · intro d u
    exact empty false true hp.2.1 _ rfl rfl

/-- Issue #914, comment 7895816167. Transport preserves both coordinates for any
restriction on the all-zero type, including restrictions yielding empty fibers. -/
theorem joint_transport (R : ℝ → Prop) (p : Table) :
    identifiedSet (Law R) observed joint p =
      identifiedSet (Compatible R) Prod.fst (fun q => (effect q, q.2)) p := by
  apply identifiedSet_eq_of_realize
  · intro m hm hp
    refine ⟨_, (forward hm).1, hp, Prod.ext (forward hm).2 ?_⟩
    simp [joint, share, hm.2.2.1]
  · intro q hq hp
    obtain ⟨hm, ho, ht⟩ := backward hq
    refine ⟨_, hm, ho.trans hp, Prod.ext ht ?_⟩
    simp [joint, share, reconstruct]

/-- Issue #914, comment 7895816167. Exact joint set for unrestricted response laws
on every valid table. The second coordinate parametrizes the whole segment. -/
theorem joint_segment {p : Table} (hp : Valid p) :
    identifiedSet Simplex observed joint p =
      {x | x.1 = p true true true + x.2 ∧ x.2 ∈ Set.Icc 0 (p true false false)} := by
  have eq : identifiedSet Simplex observed joint p =
      identifiedSet (Law (fun _ => True)) observed joint p :=
    identifiedSet_eq_of_realize (fun m hm ho => ⟨m, law_of_valid hp hm ho, ho, rfl⟩)
      (fun m hm ho => ⟨m, hm.1, ho, rfl⟩)
  rw [eq, joint_transport]
  ext x
  rw [mem_identifiedSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, b⟩, ⟨_, hl, hu, _⟩, he, rfl⟩
    change q = p at he
    subst q
    exact ⟨rfl, hl, hu⟩
  · rintro ⟨he, hl, hu⟩
    exact ⟨(p, x.2), ⟨hp, hl, hu, trivial⟩, rfl, Prod.ext he.symm rfl⟩

/-- Issue #914, comment 7895816167. Marginal attainability fails to imply joint
attainability whenever the untreated cell has positive mass under encouragement. -/
theorem marginal_gap {p : Table} (hp : Valid p) (hn : 0 < p true false false) :
    p true true true ∈ identifiedSet Simplex observed ate p ∧
    p true false false ∈ identifiedSet Simplex observed share p ∧
    (p true true true, p true false false) ∉ identifiedSet Simplex observed joint p := by
  have h (b : ℝ) (hb : b ∈ Set.Icc 0 (p true false false)) :
      (p true true true + b, b) ∈ identifiedSet Simplex observed joint p := by
    rw [joint_segment hp]
    exact ⟨rfl, hb⟩
  obtain ⟨m, hm, ho, he⟩ := mem_identifiedSet.mp (h 0 ⟨le_rfl, hn.le⟩)
  obtain ⟨n, hn', ho', he'⟩ := mem_identifiedSet.mp (h _ ⟨hn.le, le_rfl⟩)
  refine ⟨mem_identifiedSet.mpr ⟨m, hm, ho, (congrArg Prod.fst he).trans (add_zero _)⟩,
    mem_identifiedSet.mpr ⟨n, hn', ho', congrArg Prod.snd he'⟩, ?_⟩
  rw [joint_segment hp]
  exact fun hx => (lt_add_of_pos_right _ hn).ne hx.1

end Econometrics.Identification.JointResponse
