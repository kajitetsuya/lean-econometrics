module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Transfer of a statistic under likelihood weighting

A measurable version of Le Cam's third lemma (van der Vaart, Asymptotic
Statistics, 1998, Theorem 6.6, p. 90). Use likelihood ratios on the original scale.
The comparison laws can include a singular component at finite n. Retention
of unit mass under the limiting tilt is expressed by the probability of Q.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Econometrics.Statistics

private theorem weighted_layer {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (P : Measure T) (X : T → E) (L : T → ℝ) (hl : 0 ≤ᵐ[P] L)
    (hm : Measurable L) {G : Set E} (hg : MeasurableSet (X ⁻¹' G)) :
    (P.withDensity (fun w => ENNReal.ofReal (L w))) (X ⁻¹' G) =
      ∫⁻ t in Ioi (0 : ℝ), P {w | X w ∈ G ∧ t < L w} := by
  rw [withDensity_apply _ hg, lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_ae hl) hm.aemeasurable]
  apply lintegral_congr
  intro t
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hm), inter_comm]
  rfl

/-- Transfer via a joint weak limit of the statistic and likelihood ratio.
The lower bound on the alternative laws allows residual mass on null events.
No densities with respect to a common sample space or moment of order above
one are required. Local formulation of van der Vaart (1998), Theorem 6.6, p. 90. -/
theorem tendstoInDistribution_likelihoodTransfer
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [OpensMeasurableSpace (E × ℝ)] [HasOuterApproxClosed (E × ℝ)]
    {T : ℕ → Type*} [∀ i, MeasurableSpace (T i)]
    {Ω : Type*} [MeasurableSpace Ω]
    {P R : (n : ℕ) → Measure (T n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (R n)]
    {μ Q : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {X : (n : ℕ) → T n → E} {L : (n : ℕ) → T n → ℝ}
    {Z : Ω → E} {W : Ω → ℝ}
    (hx : ∀ n, Measurable (X n)) (hl : ∀ n, Measurable (L n))
    (hz : Measurable Z) (hw : Measurable W)
    (hn : ∀ n, 0 ≤ᵐ[P n] L n) (h : 0 ≤ᵐ[μ] W)
    (hr : ∀ n, (P n).withDensity (fun w => ENNReal.ofReal (L n w)) ≤ R n)
    (hq : μ.withDensity (fun w => ENNReal.ofReal (W w)) = Q)
    (hd : TendstoInDistribution (fun n w => (X n w,L n w)) atTop
      (fun w => (Z w,W w)) P μ) :
    TendstoInDistribution X atTop Z R Q := by
  refine ⟨fun n => (hx n).aemeasurable, hz.aemeasurable, ?_⟩
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hg
  change Q.map Z G ≤ liminf (fun n => (R n).map (X n) G) atTop
  simp only [Measure.map_apply hz hg.measurableSet, Measure.map_apply (hx _) hg.measurableSet]
  rw [← hq, weighted_layer μ Z W h hw (hz hg.measurableSet)]
  let f := fun n t => (P n) {w | X n w ∈ G ∧ t < L n w}
  have hop (t : ℝ) : μ {w | Z w ∈ G ∧ t < W w} ≤ liminf (fun n => f n t) atTop := by
    have hu := hg.prod (isOpen_Ioi (a := t))
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hd.tendsto hu
    change μ.map (fun w => (Z w,W w)) (G ×ˢ Ioi t) ≤
      liminf (fun n => (P n).map (fun w => (X n w,L n w)) (G ×ˢ Ioi t)) atTop at hp
    simpa only [Measure.map_apply (hz.prodMk hw) hu.measurableSet,
      Measure.map_apply ((hx _).prodMk (hl _)) hu.measurableSet] using! hp
  refine (lintegral_mono hop).trans ((lintegral_liminf_le (f := f) ?_).trans ?_)
  · intro n
    exact Antitone.measurable (show Antitone (f n) from fun s t hst =>
      measure_mono fun w hmem => ⟨hmem.1,hst.trans_lt hmem.2⟩)
  · refine liminf_le_liminf (.of_forall fun n => ?_)
    change (∫⁻ t in Ioi (0:ℝ), (P n) {w | X n w ∈ G ∧ t < L n w}) ≤ _
    rw [← weighted_layer (P n) (X n) (L n) (hn n) (hl n) (hx n hg.measurableSet)]
    exact hr n _

end Econometrics.Statistics
