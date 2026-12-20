module

public import Econometrics.Causal.DistributionalIV
public import Econometrics.Causal.RandomizedMarginals
import Mathlib.Tactic.Linarith

/-! # From potential responses to the binary encouragement experiment

Receipt depends on encouragement, while outcomes are indexed only by receipt
(exclusion). Under monotonicity, the two off-diagonal cells contain exactly
the fixed-receipt strata. The diagonal adds compliers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Econometrics.Causal.DistributionalIV

/-- Response functions on an arbitrary measurable population. -/
structure Responses (Ω Y : Type*) [MeasurableSpace Ω] [MeasurableSpace Y] where
  receipt : Bool → Ω → Bool
  outcome : Bool → Ω → Y
  hd : ∀ z, Measurable (receipt z)
  hy : ∀ d, Measurable (outcome d)
  mono : ∀ ω, receipt false ω = true → receipt true ω = true

namespace Responses
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  (r : Responses Ω Y) (μ : Measure Ω) [IsProbabilityMeasure μ]

def stable (b : Bool) : Set Ω := r.receipt (!b) ⁻¹' {b}
def compliers : Set Ω := r.receipt false ⁻¹' {false} ∩ r.receipt true ⁻¹' {true}

theorem stable_meas (b : Bool) : MeasurableSet (r.stable b) :=
  r.hd _ (measurableSet_singleton _)

theorem complier_meas : MeasurableSet r.compliers :=
  (r.hd _ (measurableSet_singleton _)).inter (r.hd _ (measurableSet_singleton _))

theorem partition_arm (b : Bool) :
    r.receipt b ⁻¹' {b} = r.stable b ∪ r.compliers := by
  ext ω
  have hm := r.mono ω
  cases b <;> cases h : r.receipt false ω <;> cases k : r.receipt true ω <;>
    simp_all [stable, compliers]

theorem disjoint_arm (b : Bool) : Disjoint (r.stable b) r.compliers := by
  apply disjoint_left.mpr
  intro ω
  cases b <;> simp [stable, compliers] <;> grind

def fixedLaw (b : Bool) : Measure Y :=
  (μ.restrict (r.stable b)).map (r.outcome b)

theorem total :
    (r.fixedLaw μ false).real univ + (r.fixedLaw μ true).real univ +
      μ.real r.compliers = 1 := by
  have h (b : Bool) : (r.fixedLaw μ b).real univ = μ.real (r.stable b) := by
    rw [fixedLaw, map_measureReal_apply (r.hy b) MeasurableSet.univ, preimage_univ,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  have he : r.receipt false ⁻¹' {false} ∪ r.stable true = univ := by
    ext ω
    cases ha : r.receipt false ω <;> simp [stable, ha]
  have hd : Disjoint (r.receipt false ⁻¹' {false}) (r.stable true) := by
    apply disjoint_left.mpr
    intro ω
    simp [stable]
  have hu := measureReal_union (μ := μ) hd (r.stable_meas true)
  rw [he, r.partition_arm, measureReal_union (r.disjoint_arm false) r.complier_meas] at hu
  rw [h, h]
  have hone : μ.real univ = 1 := by simp [measureReal_def]
  linarith

/-- Keep the actual conditional joint law, including all dependence within compliers. -/
def population (hc : μ r.compliers ≠ 0) : Population Y where
  fixed := r.fixedLaw μ
  finite b := by unfold fixedLaw; infer_instance
  share := μ.real r.compliers
  nonneg := measureReal_nonneg
  total := r.total μ
  pair := jointPotentialOutcomeLaw (cond μ r.compliers) (r.outcome false) (r.outcome true)
  prob := by
    have := cond_isProbabilityMeasure hc
    exact (Measure.isProbabilityMeasure_map_iff
      ((r.hy false).prodMk (r.hy true)).aemeasurable).mpr inferInstance

variable (hc : μ r.compliers ≠ 0)

theorem marginal_eq (b : Bool) :
    marginal (r.population μ hc) b =
      potentialOutcomeLaw (cond μ r.compliers) (r.outcome b) := by
  have h := jointPotentialOutcomeLaw_mem (cond μ r.compliers) (r.hy false) (r.hy true)
  cases b
  · exact h.1
  · exact h.2

theorem cell_eq (z b : Bool) :
    cell (r.population μ hc) z b =
      (μ.restrict (r.receipt z ⁻¹' {b})).map (r.outcome b) := by
  by_cases hz : z = b
  · subst z
    rw [cell, ite_eq_left rfl, marginal_eq, r.partition_arm,
      Measure.restrict_union (r.disjoint_arm b) r.complier_meas, Measure.map_add _ _ (r.hy b)]
    change r.fixedLaw μ b + ENNReal.ofReal (μ.real r.compliers) •
      ((cond μ r.compliers).map (r.outcome b)) = r.fixedLaw μ b + _
    rw [ofReal_measureReal, ProbabilityTheory.cond, Measure.map_smul _ (r.hy b).aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel hc (measure_ne_top _ _), one_smul]
  · rw [cell, ite_eq_right hz]
    have he : z = !b := by cases z <;> cases b <;> simp_all
    rw [he]
    rfl

/-- Joint cells computed from observed assignment, receipt and outcome. -/
def recorded (Z D : Ω → Bool) (V : Ω → Y) : Table Y :=
  fun z b => (μ.restrict (Z ⁻¹' {z} ∩ D ⁻¹' {b})).map V

/-- The principal-stratum experiment reproduces the factual joint cells under
randomization, exclusion, monotonicity and almost-sure consistency. -/
theorem observe_eq_recorded (e : Design) {Z D : Ω → Bool} {V : Ω → Y}
    (hz : Measurable Z) (hv : Measurable V) (hl : μ.map Z = e.law)
    (hcons : ∀ᵐ ω ∂μ, D ω = r.receipt (Z ω) ω ∧ V ω = r.outcome (D ω) ω)
    (hi : ∀ z b, IndepFun Z (fun ω => (r.receipt z ω, r.outcome b ω)) μ) :
    observe e (r.population μ hc) = recorded μ Z D V := by
  funext z b
  ext s hs
  have hz' := measurableSet_singleton z
  have hb := measurableSet_singleton b
  rw [observe, cell_eq, Measure.smul_apply, smul_eq_mul, Measure.map_apply (r.hy b) hs,
    Measure.restrict_apply (r.hy b hs), recorded, Measure.map_apply hv hs,
    Measure.restrict_apply (hv hs), ← hl, Measure.map_apply hz hz']
  have hind := (hi z b).measure_inter_preimage_eq_mul _ _ hz' (hb.prod hs)
  change μ (Z ⁻¹' {z} ∩ (r.receipt z ⁻¹' {b} ∩ r.outcome b ⁻¹' s)) =
    μ (Z ⁻¹' {z}) * μ (r.receipt z ⁻¹' {b} ∩ r.outcome b ⁻¹' s) at hind
  rw [inter_comm (r.outcome b ⁻¹' s), ← hind]
  apply measure_congr
  filter_upwards [hcons] with ω hw
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  grind

include hc in
/-- An observable formula for the distribution conditional on the actual complier event. -/
theorem recover_recorded (e : Design) {Z D : Ω → Bool} {V : Ω → Y}
    (hz : Measurable Z) (hv : Measurable V) (hl : μ.map Z = e.law)
    (hcons : ∀ᵐ ω ∂μ, D ω = r.receipt (Z ω) ω ∧ V ω = r.outcome (D ω) ω)
    (hi : ∀ z b, IndepFun Z (fun ω => (r.receipt z ω, r.outcome b ω)) μ) (b : Bool) :
    recovered e (recorded μ Z D V) b =
      potentialOutcomeLaw (ProbabilityTheory.cond μ r.compliers) (r.outcome b) := by
  have hp : 0 < (r.population μ hc).share :=
    ENNReal.toReal_pos hc (measure_ne_top _ _)
  rw [← r.observe_eq_recorded μ hc e hz hv hl hcons hi, recover e _ hp, marginal_eq]

end Responses
end Econometrics.Causal.DistributionalIV
