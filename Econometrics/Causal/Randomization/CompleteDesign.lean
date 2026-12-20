module

public import Econometrics.Causal.Randomization.Basic
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Finset.Powerset

/-!
# Completely randomized designs

An assignment is a Boolean profile, with `true` denoting treatment. The design draws
uniformly among all assignments having the specified number of treated units.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Econometrics.Causal

/-- A completely randomized design with two nonempty arms on a finite population. -/
structure CompleteDesign (UnitIndex : Type*) [Fintype UnitIndex] where
  /-- The number of treated units. -/
  treatedCount : ℕ
  treated_pos : 0 < treatedCount
  treated_lt_card : treatedCount < Fintype.card UnitIndex

namespace CompleteDesign

variable {UnitIndex : Type*} [Fintype UnitIndex]

/-- The number of control units. -/
@[expose] def controlCount (design : CompleteDesign UnitIndex) : ℕ :=
  Fintype.card UnitIndex - design.treatedCount

theorem control_pos (design : CompleteDesign UnitIndex) : 0 < design.controlCount :=
  Nat.sub_pos_of_lt design.treated_lt_card

private theorem armCards_add (z : UnitIndex → Bool) :
    (Finset.univ.filter fun i => z i = true).card +
      (Finset.univ.filter fun i => z i = false).card = Fintype.card UnitIndex := by
  have h (i : UnitIndex) : (¬ z i = true) ↔ z i = false := by cases z i <;> simp
  simpa only [h, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => z i = true)

private noncomputable def assignmentEmbedding (arm : Bool) :
    Finset UnitIndex ↪ (UnitIndex → Bool) := by
  classical
  refine ⟨fun s i => if i ∈ s then arm else !arm, ?_⟩
  intro s t h
  ext i
  have hi := congrFun h i
  cases arm <;> by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

omit [Fintype UnitIndex] in
private theorem assignmentEmbedding_eq_arm (arm : Bool) (s : Finset UnitIndex) (i : UnitIndex) :
    assignmentEmbedding arm s i = arm ↔ i ∈ s := by
  classical
  cases arm <;> by_cases hi : i ∈ s <;> simp [assignmentEmbedding, hi]

private noncomputable def assignmentsWithCount (arm : Bool) (count : ℕ) :
    Finset (UnitIndex → Bool) :=
  (Finset.univ.powersetCard count).map (assignmentEmbedding arm)

private theorem mem_assignmentsWithCount (arm : Bool) (count : ℕ) (z : UnitIndex → Bool) :
    z ∈ assignmentsWithCount arm count ↔
      (Finset.univ.filter fun i => z i = arm).card = count := by
  classical
  let units := Finset.univ.filter fun i => z i = arm
  have extract (s : Finset UnitIndex) :
      (Finset.univ.filter fun i => assignmentEmbedding arm s i = arm) = s := by
    ext i
    simp [assignmentEmbedding_eq_arm]
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hz
    rw [extract]
    exact (Finset.mem_powersetCard.mp hs).2
  · intro hz
    refine Finset.mem_map.mpr ⟨units, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hz⟩, ?_⟩
    funext i
    cases ha : arm <;> cases hz' : z i <;> simp [assignmentEmbedding, units, ha, hz']

/-- The finite support of the assignment law. -/
noncomputable def assignments (design : CompleteDesign UnitIndex) :
    Finset (UnitIndex → Bool) :=
  assignmentsWithCount true design.treatedCount

theorem mem_assignments_iff (design : CompleteDesign UnitIndex) (z : UnitIndex → Bool) :
    z ∈ design.assignments ↔
      (Finset.univ.filter fun i => z i = true).card = design.treatedCount :=
  mem_assignmentsWithCount true _ z

theorem fixedCounts_of_mem (design : CompleteDesign UnitIndex) {z : UnitIndex → Bool}
    (hz : z ∈ design.assignments) :
    (Finset.univ.filter fun i => z i = true).card = design.treatedCount ∧
      (Finset.univ.filter fun i => z i = false).card = design.controlCount := by
  have ht := (design.mem_assignments_iff z).mp hz
  have hsum := armCards_add z
  exact ⟨ht, by unfold controlCount; omega⟩

private theorem assignments_eq_control (design : CompleteDesign UnitIndex) :
    design.assignments = assignmentsWithCount false design.controlCount := by
  ext z
  rw [mem_assignments_iff, mem_assignmentsWithCount]
  have hsum := armCards_add z
  have hle := design.treated_lt_card
  unfold controlCount
  omega

private theorem card_assignmentsWithCount (arm : Bool) (count : ℕ) :
    (assignmentsWithCount (UnitIndex := UnitIndex) arm count).card =
      (Fintype.card UnitIndex).choose count := by
  simp [assignmentsWithCount, Finset.card_powersetCard]

theorem card_assignments (design : CompleteDesign UnitIndex) :
    design.assignments.card = (Fintype.card UnitIndex).choose design.treatedCount :=
  card_assignmentsWithCount true _

section Measure

variable [MeasurableSpace (UnitIndex → Bool)] [MeasurableSingletonClass (UnitIndex → Bool)]

/-- The uniform probability law on the complete design's assignment support. -/
noncomputable def law (design : CompleteDesign UnitIndex) : Measure (UnitIndex → Bool) :=
  Measure.uniformOfFinset design.assignments

instance (design : CompleteDesign UnitIndex) : IsProbabilityMeasure design.law := by
  classical
  have hcard : 0 < design.assignments.card := by
    rw [design.card_assignments]
    exact Nat.choose_pos design.treated_lt_card.le
  refine ⟨?_⟩
  simp only [law, Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast hcard.ne') (ENNReal.natCast_ne_top _)

theorem law_singleton (design : CompleteDesign UnitIndex) (z : UnitIndex → Bool) :
    design.law {z} =
      if z ∈ design.assignments then (design.assignments.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hz : z ∈ design.assignments
  · simpa only [law, ite_eq_left hz] using Measure.uniformOfFinset_apply_singleton_of_mem hz
  · simpa only [law, ite_eq_right hz] using Measure.uniformOfFinset_apply_singleton_of_notMem hz

theorem law_singleton_ne_zero_iff (design : CompleteDesign UnitIndex) (z : UnitIndex → Bool) :
    design.law {z} ≠ 0 ↔ z ∈ design.assignments := by
  classical
  rw [law_singleton]
  by_cases hz : z ∈ design.assignments <;> simp [hz]

theorem ae_fixedCounts (design : CompleteDesign UnitIndex) :
    ∀ᵐ z ∂design.law,
      (Finset.univ.filter fun i => z i = true).card = design.treatedCount ∧
        (Finset.univ.filter fun i => z i = false).card = design.controlCount := by
  classical
  rw [ae_iff, law, Measure.uniformOfFinset_apply]
  simp
  intro z hz
  exact design.fixedCounts_of_mem hz

private theorem uniform_arm_marginal (arm : Bool) (count : ℕ) (i : UnitIndex)
    (hpos : 0 < count) (hle : count ≤ Fintype.card UnitIndex) :
    Measure.uniformOfFinset (assignmentsWithCount arm count)
        (exposureEvent (fun z j => z j) arm i) =
      (count : ℝ≥0∞) / Fintype.card UnitIndex := by
  classical
  rw [Measure.uniformOfFinset_apply, card_assignmentsWithCount, assignmentsWithCount,
    Finset.filter_map, Finset.card_map]
  have hpredicate (s : Finset UnitIndex) :
      assignmentEmbedding arm s ∈ exposureEvent (fun z j => z j) arm i ↔ {i} ⊆ s := by
    simpa [exposureEvent] using assignmentEmbedding_eq_arm arm s i
  simp only [Function.comp_apply, hpredicate]
  rw [Finset.card_filter_powersetCard_subset {i} Finset.univ count
    (Finset.subset_univ _) (by simpa)]
  simp only [Finset.card_singleton, Finset.card_univ]
  have hcard : 0 < Fintype.card UnitIndex := lt_of_lt_of_le hpos hle
  have hidentity :
      Fintype.card UnitIndex * (Fintype.card UnitIndex - 1).choose (count - 1) =
        (Fintype.card UnitIndex).choose count * count := by
    simpa [Nat.sub_add_cancel (Nat.succ_le_of_lt hcard),
      Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)] using
        Nat.add_one_mul_choose_eq (Fintype.card UnitIndex - 1) (count - 1)
  -- Divide the two equivalent cross-products by the positive denominators.
  have hratio :
      ((Nat.choose (Fintype.card UnitIndex - 1) (count - 1) : ℕ) : ℝ≥0) /
          (Nat.choose (Fintype.card UnitIndex) count : ℝ≥0) =
        (count : ℝ≥0) / Fintype.card UnitIndex := by
    apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hle).ne')
      (by exact_mod_cast hcard.ne')).2
    have hcross : (Fintype.card UnitIndex - 1).choose (count - 1) * Fintype.card UnitIndex =
        count * (Fintype.card UnitIndex).choose count := by
      simpa only [Nat.mul_comm] using hidentity
    exact_mod_cast hcross
  have hchooseNN : (↑((Fintype.card UnitIndex).choose count) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hcardNN : (↑(Fintype.card UnitIndex) : ℝ≥0) ≠ 0 := by exact_mod_cast hcard.ne'
  simpa only [ENNReal.coe_div hchooseNN, ENNReal.coe_div hcardNN, ENNReal.coe_natCast] using
    congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hratio

theorem law_exposureEvent_true (design : CompleteDesign UnitIndex) (i : UnitIndex) :
    design.law (exposureEvent (fun z j => z j) true i) =
      (design.treatedCount : ℝ≥0∞) / Fintype.card UnitIndex := by
  simpa only [law, assignments] using
    uniform_arm_marginal true design.treatedCount i design.treated_pos design.treated_lt_card.le

theorem law_exposureEvent_false (design : CompleteDesign UnitIndex) (i : UnitIndex) :
    design.law (exposureEvent (fun z j => z j) false i) =
      (design.controlCount : ℝ≥0∞) / Fintype.card UnitIndex := by
  rw [law, design.assignments_eq_control]
  exact uniform_arm_marginal false _ i design.control_pos (Nat.sub_le _ _)

theorem law_real_exposureEvent_true (design : CompleteDesign UnitIndex) (i : UnitIndex) :
    design.law.real (exposureEvent (fun z j => z j) true i) =
      (design.treatedCount : ℝ) / Fintype.card UnitIndex := by
  simp [Measure.real, design.law_exposureEvent_true]

theorem law_real_exposureEvent_false (design : CompleteDesign UnitIndex) (i : UnitIndex) :
    design.law.real (exposureEvent (fun z j => z j) false i) =
      (design.controlCount : ℝ) / Fintype.card UnitIndex := by
  simp [Measure.real, design.law_exposureEvent_false]

end Measure

end CompleteDesign

end Econometrics.Causal
