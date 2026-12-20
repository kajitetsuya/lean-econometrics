module

public import Econometrics.Causal.DistributionalIV

/-! # Sharp identified sets for complier dependence -/

@[expose] public section

open MeasureTheory Set Econometrics.Identification
noncomputable section
namespace Econometrics.Causal.DistributionalIV

variable {Y T : Type*} [MeasurableSpace Y] (e : Design) (m : Population Y)

/-- Marginal restrictions implied by a full table. -/
def compatiblePairs (P : Table Y) : Set (Measure (Y × Y)) :=
  couplings (recovered e P false) (recovered e P true)

theorem pair_mem (h : 0 < m.share) : m.pair ∈ compatiblePairs e (observe e m) := by
  rw [compatiblePairs, recover e m h, recover e m h]
  exact ⟨rfl, rfl⟩

/-- Valid bounds over couplings remain valid under arbitrary further restrictions. -/
theorem restricted_subset (P : Table Y) (A : Population Y → Prop)
    (t : Measure (Y × Y) → T) :
    identifiedSet (fun n => A n ∧ 0 < n.share) (observe e) (fun n => t n.pair) P ⊆
      t '' compatiblePairs e P := by
  intro x hx
  obtain ⟨n, ⟨_, hn⟩, rfl, rfl⟩ := mem_identifiedSet.mp hx
  exact ⟨_, pair_mem e n hn, rfl⟩

/-- Only the dependence of complier outcomes changes. -/
def replacePair (π : Measure (Y × Y)) (hp : IsProbabilityMeasure π) : Population Y :=
  { m with pair := π, prob := hp }

theorem observe_replacePair (π : Measure (Y × Y)) (hp : IsProbabilityMeasure π)
    (hc : π ∈ couplings m.pair.fst m.pair.snd) :
    observe e (replacePair m π hp) = observe e m := by
  have hm (d : Bool) : marginal (replacePair m π hp) d = marginal m d := by
    cases d
    · exact hc.1
    · exact hc.2
  funext z d
  rw [observe, observe, cell, cell, hm]
  rfl

/-- Every candidate pair can be lifted without changing either fixed-receipt
stratum, the first stage or the design. -/
theorem realize_pair (h : 0 < m.share) {π : Measure (Y × Y)}
    (hp : π ∈ compatiblePairs e (observe e m)) :
    ∃ n : Population Y, 0 < n.share ∧ observe e n = observe e m ∧ n.pair = π := by
  rw [compatiblePairs, recover e m h, recover e m h] at hp
  have := m.prob
  have hc : π ∈ couplings m.pair.fst m.pair.snd := hp
  exact ⟨replacePair m π (coupling_probability hc), h, observe_replacePair e m π _ hc, rfl⟩

/-- Exact range for any functional of the joint complier outcome law. No
attainment or continuity assumption is used. -/
theorem identifiedSet_eq_couplings (h : 0 < m.share) (t : Measure (Y × Y) → T) :
    identifiedSet (fun n : Population Y => 0 < n.share) (observe e)
      (fun n => t n.pair) (observe e m) =
        t '' compatiblePairs e (observe e m) := by
  change _ = identifiedSet (fun π : Measure (Y × Y) => π.fst = recovered e (observe e m) false)
    Measure.snd t (recovered e (observe e m) true)
  apply identifiedSet_eq_of_realize
  · intro n hn ho
    have hc := pair_mem e n hn
    rw [ho] at hc
    exact ⟨n.pair, hc.1, hc.2, rfl⟩
  · intro π hf hs
    obtain ⟨n, hn, ho, rfl⟩ := realize_pair e m h (π := π) ⟨hf, hs⟩
    exact ⟨n, hn, ho, rfl⟩

end Econometrics.Causal.DistributionalIV
