module

public import Econometrics.Causal.Randomization.CompleteDesign
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two-stage randomized saturation designs

The first stage assigns strategies to groups under a joint law. Given this
profile, groups independently draw complete randomizations with the selected
treatment counts. Counts zero and full size yield deterministic allocations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Econometrics.Causal.Saturation

section WithinGroup

variable {V : Type*} [Fintype V]

/-- The within-group assignment law, including zero and full saturation.
The design below only uses counts at most the group size. -/
noncomputable def withinLaw (k : ℕ) : Measure (V → Bool) :=
  if hk : 0 < k ∧ k < Fintype.card V then
    (CompleteDesign.mk k hk.1 hk.2 : CompleteDesign V).law
  else if k = 0 then Measure.dirac (fun _ => false) else Measure.dirac (fun _ => true)

instance (k : ℕ) : IsProbabilityMeasure (withinLaw (V := V) k) := by
  unfold withinLaw
  split_ifs <;> infer_instance

theorem withinLaw_interior {k : ℕ} (hk : 0 < k) (hcard : k < Fintype.card V) :
    withinLaw (V := V) k = (CompleteDesign.mk k hk hcard : CompleteDesign V).law := by
  simp [withinLaw, hk, hcard]

@[simp] theorem withinLaw_zero : withinLaw (V := V) 0 = Measure.dirac (fun _ => false) := by
  simp [withinLaw]

theorem withinLaw_full (hV : 0 < Fintype.card V) :
    withinLaw (V := V) (Fintype.card V) = Measure.dirac (fun _ => true) := by
  simp [withinLaw, hV.ne']

/-- The allocation has the planned number of treated units almost surely. -/
theorem ae_treatedCount (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∀ᵐ z ∂(withinLaw (V := V) k),
      (Finset.univ.filter fun i => z i = true).card = k := by
  by_cases hpos : 0 < k
  · rcases hk.lt_or_eq with hlt | hfull
    · rw [withinLaw_interior hpos hlt]
      exact (CompleteDesign.ae_fixedCounts (CompleteDesign.mk k hpos hlt)).mono fun z hz => hz.1
    · subst k
      rw [withinLaw_full hpos]
      simp
  · have hzero : k = 0 := by omega
    subst k
    rw [withinLaw_zero]
    simp

/-- The inclusion probability of each untreated unit is its group's untreated fraction. -/
theorem withinLaw_untreated (k : ℕ) (hk : k ≤ Fintype.card V) (i : V) :
    withinLaw k {z : V → Bool | z i = false} =
      (Fintype.card V - k : ℕ) / (Fintype.card V : ℝ≥0∞) := by
  let _ : Nonempty V := ⟨i⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos
  by_cases hpos : 0 < k
  · rcases hk.lt_or_eq with hlt | hfull
    · rw [withinLaw_interior hpos hlt]
      exact CompleteDesign.law_exposureEvent_false (CompleteDesign.mk k hpos hlt) i
    · subst k
      rw [withinLaw_full hV]
      simp [Measure.dirac_apply]
  · have hzero : k = 0 := by omega
    subst k
    rw [withinLaw_zero]
    have hn : (Fintype.card V : ℝ≥0∞) ≠ 0 := by exact_mod_cast hV.ne'
    simp [ENNReal.div_self hn (by simp)]

end WithinGroup

section TwoStage

variable {G S : Type*} {U : G → Type*} [Fintype G] [Fintype S] [∀ g, Fintype (U g)]
  [MeasurableSpace S] [MeasurableSingletonClass S]

abbrev Profile (G S : Type*) (U : G → Type*) := (G → S) × (∀ g, U g → Bool)

/-- The first-stage joint assignment law and the treatment count commanded by
each group and strategy. Different groups may have different sizes. -/
structure Design (G S : Type*) (U : G → Type*) [Fintype G] [Fintype S]
    [∀ g, Fintype (U g)] [MeasurableSpace S] where
  strategyLaw : Measure (G → S)
  strategy_probability : IsProbabilityMeasure strategyLaw
  treatedCount : G → S → ℕ
  count_le : ∀ g s, treatedCount g s ≤ Fintype.card (U g)

namespace Design

variable (d : Design G S U)

instance : IsProbabilityMeasure d.strategyLaw := d.strategy_probability

/-- Conditional on the strategy profile, draw allocations independently across groups. -/
noncomputable def allocationKernel : Kernel (G → S) (∀ g, U g → Bool) :=
  ⟨fun a => Measure.pi (fun g => withinLaw (d.treatedCount g (a g))), measurable_of_finite _⟩

instance : IsMarkovKernel d.allocationKernel :=
  ⟨fun _ => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

/-- The joint law of strategy and treatment profiles. -/
noncomputable def law : Measure (Profile G S U) := d.strategyLaw ⊗ₘ d.allocationKernel

instance : IsProbabilityMeasure d.law := by unfold law; infer_instance

/-- Strategies and actual untreated receipt are separate conditions on the observed profile. -/
def untreatedExposure (g : G) (s : S) (i : U g) : Set (Profile G S U) :=
  {a | a.1 g = s ∧ a.2 g i = false}

theorem measurableSet_untreatedExposure (g : G) (s : S) (i : U g) :
    MeasurableSet (untreatedExposure g s i) :=
  (Set.toFinite _).measurableSet

theorem allocation_preserving (a : G → S) (g : G) :
    MeasurePreserving (fun z : ∀ h, U h → Bool => z g) (d.allocationKernel a)
      (withinLaw (d.treatedCount g (a g))) :=
  measurePreserving_eval (fun h => withinLaw (d.treatedCount h (a h))) g

/-- The joint exposure probability factors into the strategy marginal and the
untreated fraction prescribed for that group by that strategy. -/
theorem law_untreatedExposure (g : G) (s : S) (i : U g) :
    d.law (untreatedExposure g s i) =
      d.strategyLaw {a | a g = s} *
        ((Fintype.card (U g) - d.treatedCount g s : ℕ) / (Fintype.card (U g) : ℝ≥0∞)) := by
  let A : Set (G → S) := {a | a g = s}
  let B : Set (U g → Bool) := {z | z i = false}
  let T : Set (∀ h, U h → Bool) := (fun z => z g) ⁻¹' B
  have hA : MeasurableSet A := (Set.toFinite _).measurableSet
  have hB : MeasurableSet B := (Set.toFinite _).measurableSet
  have hT : MeasurableSet T := (measurable_pi_apply g) hB
  change (d.strategyLaw ⊗ₘ d.allocationKernel) (A ×ˢ T) = _
  rw [Measure.compProd_apply_prod hA hT, mul_comm]
  rw [← setLIntegral_const A]
  apply setLIntegral_congr_fun hA
  intro a ha
  have hh : a g = s := ha
  change d.allocationKernel a ((fun z : ∀ h, U h → Bool => z g) ⁻¹' B) = _
  rw [← Measure.map_apply (d.allocation_preserving a g).measurable hB,
    (d.allocation_preserving a g).map_eq, hh]
  exact withinLaw_untreated (d.treatedCount g s) (d.count_le g s) i

theorem law_untreatedExposure_full (g : G) (s : S) (i : U g)
    (h : d.treatedCount g s = Fintype.card (U g)) :
    d.law (untreatedExposure g s i) = 0 := by
  rw [d.law_untreatedExposure g s i, h]
  simp

end Design
end TwoStage
end Econometrics.Causal.Saturation
