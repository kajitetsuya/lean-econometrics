module

public import Econometrics.Causal.MarginalLaws
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability

/-! # Recovering a marginal law in a randomized treatment arm

D is the treatment actually applied. For encouragement designs an assignment
outcome must be used if the independent variable is the encouragement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Econometrics.Identification
noncomputable section
namespace Econometrics.Causal

variable {Ω D Y : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace Y]

/-- Consistency only in the arm of interest, allowing null exceptions. -/
def ConsistentInArm (μ : Measure Ω) (d : Ω → D) (a : D) (y v : Ω → Y) : Prop :=
  ∀ᵐ ω ∂μ, d ω = a → y ω = v ω

omit [MeasurableSpace D] [MeasurableSpace Y] in
theorem ConsistentInArm.inter_eq {μ : Measure Ω} {d : Ω → D} {a : D} {y v : Ω → Y}
    (hc : ConsistentInArm μ d a y v) {B : Set Ω} (hB : B ⊆ d ⁻¹' {a}) (s : Set Y) :
    μ (B ∩ y ⁻¹' s) = μ (B ∩ v ⁻¹' s) := by
  apply measure_congr
  filter_upwards [hc] with ω hw
  simp only [mem_inter_iff, mem_preimage]
  apply propext
  exact and_congr_right fun hb => by rw [hw (hB hb)]

variable [MeasurableSingletonClass D]

/-- Observable outcome law conditional on treatment a. Use on positive arms. -/
def observedArmLaw (P : Measure (D × Y)) (a : D) : Measure Y :=
  (ProbabilityTheory.cond P (Prod.fst ⁻¹' {a})).map Prod.snd

/-- Armwise independence suffices. No joint independence of the response vector is assumed. -/
theorem randomized_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : Ω → D} {y v : Ω → Y} (a : D)
    (hd : Measurable d) (hy : Measurable y) (hv : Measurable v)
    (hc : ConsistentInArm μ d a y v) (hi : IndepFun d v μ)
    (hp : μ (d ⁻¹' {a}) ≠ 0) :
    potentialOutcomeLaw μ v = observedArmLaw (μ.map fun ω => (d ω, y ω)) a := by
  ext s hs
  have ha := measurableSet_singleton a
  have h : MeasurableSet ((Prod.fst : D × Y → D) ⁻¹' {a}) := measurable_fst ha
  rw [potentialOutcomeLaw, Measure.map_apply hv hs, observedArmLaw,
    Measure.map_apply measurable_snd hs, ProbabilityTheory.cond_apply h,
    Measure.map_apply (hd.prodMk hy) h,
    Measure.map_apply (hd.prodMk hy) (h.inter (measurable_snd hs))]
  change μ (v ⁻¹' s) = (μ (d ⁻¹' {a}))⁻¹ * μ (d ⁻¹' {a} ∩ y ⁻¹' s)
  rw [hc.inter_eq Subset.rfl s, hi.measure_inter_preimage_eq_mul _ _ ha hs,
    ← mul_assoc, ENNReal.inv_mul_cancel hp (measure_ne_top _ _), one_mul]

/-- Point identification at any feasible observed treatment-outcome law. -/
theorem pointIdentified_randomized (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : Ω → D} {y v : Ω → Y} (a : D)
    (hd : Measurable d) (hy : Measurable y) (hv : Measurable v)
    (hc : ConsistentInArm μ d a y v) (hi : IndepFun d v μ)
    (hp : μ (d ⁻¹' {a}) ≠ 0) :
    PointIdentified (fun ν : Measure Ω => IsProbabilityMeasure ν ∧
      ConsistentInArm ν d a y v ∧ IndepFun d v ν ∧ ν (d ⁻¹' {a}) ≠ 0)
      (fun ν => ν.map (fun ω => (d ω, y ω))) (fun ν => potentialOutcomeLaw ν v)
      (μ.map fun ω => (d ω, y ω)) := by
  apply pointIdentified_of_constant (t := observedArmLaw (μ.map fun ω => (d ω, y ω)) a)
    μ ⟨inferInstance, hc, hi, hp⟩ rfl
  rintro ν ⟨hν, h, i, p⟩ he
  rw [randomized_marginal ν a hd hy hv h i p, he]

end Econometrics.Causal
