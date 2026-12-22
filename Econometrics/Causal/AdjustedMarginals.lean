module

public import Econometrics.Causal.RandomizedMarginals
public import Econometrics.Causal.TrialTransport
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Distributional adjustment under selection on observables

Replace factual treatment with arm a while keeping the population covariate
distribution. Absolute continuity of this intervention law with respect to the
factual design is arm-specific overlap. No uniform lower bound is required.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Econometrics.Identification
open scoped ENNReal
noncomputable section
namespace Econometrics.Causal

variable {Ω X D Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace D]
  [MeasurableSpace Y]

/-- Distribution of (covariates, fixed treatment) induced by a factual design. -/
def setArm (P : Measure (X × D)) (a : D) : Measure (X × D) :=
  P.map (fun z => (z.1, a))

/-- An observable event functional. Its weight is the density of the intervention
design relative to the observed design. -/
def weightedArmEvent (P : Measure ((X × D) × Y)) (a : D) (s : Set Y) : ℝ≥0∞ :=
  ∫⁻ z, (setArm P.fst a).rnDeriv P.fst z.1 * s.indicator (fun _ => (1 : ℝ≥0∞)) z.2 ∂P

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace D] [Nonempty D]
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : Ω → X} {d : Ω → D} {y v : Ω → Y} {a : D}

omit [Nonempty D] [StandardBorelSpace Ω] in
/-- In the selected arm, factual and potential conditional probabilities agree.
The event-by-event argument does not select conditional laws at unsupported points. -/
private theorem arm_consistency_ae (hx : Measurable x) (hd : Measurable d)
    (hy : Measurable y) (hv : Measurable v) (hc : ConsistentInArm μ d a y v)
    {s : Set Y} (hs : MeasurableSet s) :
    let w := fun ω => (x ω, d ω)
    (fun z => condDistrib y w μ z s) =ᵐ[(μ.map w).restrict (Prod.snd ⁻¹' {a})]
      (fun z => condDistrib v w μ z s) := by
  intro w
  have hw : Measurable w := hx.prodMk hd
  have ha : MeasurableSet ((Prod.snd : X × D → D) ⁻¹' {a}) :=
    measurable_snd (measurableSet_singleton _)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Kernel.measurable_coe _ hs) (Kernel.measurable_coe _ hs)
  intro B hB _
  rw [Measure.restrict_restrict hB, Measure.restrict_map hw (hB.inter ha),
    lintegral_map (Kernel.measurable_coe _ hs) hw,
    lintegral_map (Kernel.measurable_coe _ hs) hw,
    setLIntegral_preimage_condDistrib hw hy.aemeasurable hs (hB.inter ha),
    setLIntegral_preimage_condDistrib hw hv.aemeasurable hs (hB.inter ha)]
  exact hc.inter_eq (B := w ⁻¹' (B ∩ (Prod.snd ⁻¹' {a}))) (fun _ h => h.2) s

/-- Standardization averages the observed conditional distribution over the
population covariate law, with the treatment coordinate fixed. -/
theorem standardized_marginal (hx : Measurable x) (hd : Measurable d)
    (hy : Measurable y) (hv : Measurable v) (hc : ConsistentInArm μ d a y v)
    (hi : d ⟂ᵢ[x, hx; μ] v)
    (hp : setArm (μ.map fun ω => (x ω, d ω)) a ≪ μ.map fun ω => (x ω, d ω)) :
    potentialOutcomeLaw μ v =
      TrialTransport.counterfactual (setArm (μ.map fun ω => (x ω, d ω)) a)
        (condDistrib y (fun ω => (x ω, d ω)) μ) := by
  let w := fun ω => (x ω, d ω)
  have hw : Measurable w := hx.prodMk hd
  have hmap : setArm (μ.map w) a = μ.map (fun ω => (x ω, a)) := by
    rw [setArm, Measure.map_map (measurable_fst.prodMk measurable_const) hw]
    rfl
  have hprob : IsProbabilityMeasure (setArm (μ.map w) a) := by
    rw [hmap]
    exact (Measure.isProbabilityMeasure_map_iff (hx.prodMk measurable_const).aemeasurable).mpr
      inferInstance
  have hci := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hv hd hx).mp hi
  ext s hs
  change potentialOutcomeLaw μ v s =
    TrialTransport.counterfactual (setArm (μ.map w) a) (condDistrib y w μ) s
  have ha : MeasurableSet ((Prod.snd : X × D → D) ⁻¹' {a}) :=
    measurable_snd (measurableSet_singleton _)
  have hmem : ∀ᵐ z ∂setArm (μ.map w) a, z ∈ Prod.snd ⁻¹' {a} := by
    rw [hmap]
    apply (ae_map_iff (p := fun z : X × D => z ∈ Prod.snd ⁻¹' {a})
      (f := fun ω => (x ω, a)) (hx.prodMk measurable_const).aemeasurable ha).mpr
    exact Filter.Eventually.of_forall fun _ => rfl
  have hcons := (ae_restrict_iff' ha).mp (arm_consistency_ae hx hd hy hv hc hs)
  have he : (fun z => condDistrib y w μ z s) =ᵐ[setArm (μ.map w) a]
      (fun z => condDistrib v x μ z.1 s) := by
    filter_upwards [hmem, hp.ae_le hcons, hp.ae_eq hci] with z hz h₁ h₂
    exact (h₁ hz).trans (congrArg (fun m : Measure Y => m s) h₂)
  have hm : Measurable (fun z : X × D => condDistrib v x μ z.1 s) :=
    (Kernel.measurable_coe _ hs).comp measurable_fst
  rw [TrialTransport.counterfactual_apply _ _ hs, lintegral_congr_ae he, hmap,
    lintegral_map hm (hx.prodMk measurable_const), potentialOutcomeLaw, Measure.map_apply hv hs]
  simpa using (setLIntegral_preimage_condDistrib hx hv.aemeasurable hs MeasurableSet.univ).symm

/-- The same probability is computable directly from the observed joint law.
Only support in this one arm is required. -/
theorem adjusted_marginal_event (hx : Measurable x) (hd : Measurable d)
    (hy : Measurable y) (hv : Measurable v) (hc : ConsistentInArm μ d a y v)
    (hi : d ⟂ᵢ[x, hx; μ] v)
    (hp : setArm (μ.map fun ω => (x ω, d ω)) a ≪ μ.map fun ω => (x ω, d ω))
    {s : Set Y} (hs : MeasurableSet s) :
    potentialOutcomeLaw μ v s =
      weightedArmEvent (μ.map fun ω => ((x ω, d ω), y ω)) a s := by
  have hw := hx.prodMk hd
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hw.aemeasurable).mpr inferInstance
  have hq : IsProbabilityMeasure (setArm (μ.map fun ω => (x ω, d ω)) a) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk measurable_const).aemeasurable).mpr inferInstance
  rw [standardized_marginal hx hd hy hv hc hi hp,
    TrialTransport.counterfactual_eq_density_weighted _ _ hp _ hs,
    compProd_map_condDistrib hw.aemeasurable hy.aemeasurable,
    weightedArmEvent, Measure.fst_map_prodMk hw hy]

/-- The whole response distribution is identified at a feasible observed law. -/
theorem pointIdentified_adjusted (hx : Measurable x) (hd : Measurable d)
    (hy : Measurable y) (hv : Measurable v) (hc : ConsistentInArm μ d a y v)
    (hi : d ⟂ᵢ[x, hx; μ] v)
    (hp : setArm (μ.map fun ω => (x ω, d ω)) a ≪ μ.map fun ω => (x ω, d ω)) :
    PointIdentified (fun ν : Measure Ω => ∃ _ : IsProbabilityMeasure ν,
      ConsistentInArm ν d a y v ∧ (d ⟂ᵢ[x, hx; ν] v) ∧
      setArm (ν.map fun ω => (x ω, d ω)) a ≪ ν.map fun ω => (x ω, d ω))
      (fun ν => ν.map fun ω => ((x ω, d ω), y ω)) (fun ν => potentialOutcomeLaw ν v)
      (μ.map fun ω => ((x ω, d ω), y ω)) := by
  apply pointIdentified_of_constant (t := potentialOutcomeLaw μ v) μ ⟨inferInstance, hc, hi, hp⟩ rfl
  rintro ν ⟨hν, c, i, p⟩ he
  ext s hs
  rw [adjusted_marginal_event hx hd hy hv c i p hs,
    adjusted_marginal_event hx hd hy hv hc hi hp hs, he]

end Econometrics.Causal
