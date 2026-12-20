module

public import Econometrics.Statistics.Sampling.LikelihoodTransfer
import Econometrics.Statistics.Sampling.ExperimentLimits
import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic.NormNum

/-! # Contiguity from preservation of likelihood mass -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Econometrics.Statistics

/-- A unit-mass limit of likelihood weights transfers vanishing probabilities
even with a residual singular part in the alternative. Sufficient direction
of van der Vaart (1998) Lemma 6.4, p. 88, via Theorem 6.6, p. 90. -/
theorem contiguity_of_likelihood_limit
    {T : ℕ → Type*} [∀ i, MeasurableSpace (T i)] {Ω : Type*} [MeasurableSpace Ω]
    {P R : (n : ℕ) → Measure (T n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (R n)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : (n : ℕ) → T n → ℝ} {W : Ω → ℝ}
    (hl : ∀ n, Measurable (L n)) (hw : Measurable W)
    (hn : ∀ n, 0 ≤ᵐ[P n] L n) (h : 0 ≤ᵐ[μ] W)
    (hr : ∀ n, (P n).withDensity (fun w => ENNReal.ofReal (L n w)) ≤ R n)
    (mass : ∫⁻ w, ENNReal.ofReal (W w) ∂μ = 1)
    (hd : TendstoInDistribution L atTop W P μ)
    {A : (n : ℕ) → Set (T n)} (hm : ∀ n, MeasurableSet (A n))
    (ha : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => (R n).real (A n)) atTop (𝓝 0) := by
  let Q := μ.withDensity (fun w => ENNReal.ofReal (W w))
  have : IsProbabilityMeasure Q := by
    constructor
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact mass
  let Y := fun n => (A n).indicator (fun _ => (1 : ℝ))
  have hy (n : ℕ) : Measurable (Y n) := measurable_const.indicator (hm n)
  have hz : TendstoInDistribution (fun n w => ((0:ℝ), L n w)) atTop
      (fun w => ((0:ℝ), W w)) P μ :=
    hd.continuous_comp (g := fun x => ((0:ℝ),x)) (continuous_const.prodMk continuous_id)
  have hj : TendstoInDistribution (fun n w => (Y n w,L n w)) atTop
      (fun w => ((0:ℝ), W w)) P μ := by
    refine tendstoInDistribution_of_negligibleAlong hz
      (fun n => ((hy n).prodMk (hl n)).aemeasurable) ?_
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun _ => measureReal_nonneg) ?_
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw'
    by_contra hh
    have he : Y n w = 0 := indicator_of_notMem hh _
    change ε ≤ ‖(Y n w,L n w) - ((0:ℝ),L n w)‖ at hw'
    rw [he,sub_self,norm_zero] at hw'
    exact hε.not_ge hw'
  have ht := tendstoInDistribution_likelihoodTransfer (Q := Q) hy hl
    (measurable_const (a := (0:ℝ))) hw hn h hr rfl hj
  have hb : (Q.map (fun _ => (0:ℝ))) (frontier (Ioi (1/2:ℝ))) = 0 := by
    rw [frontier_Ioi, Measure.map_apply measurable_const (measurableSet_singleton _)]
    norm_num [Set.preimage]
  have hh := tendsto_measureReal_acceptance ht measurableSet_Ioi hb
  have he (n : ℕ) : {w | Y n w ∈ Ioi (1/2:ℝ)} = A n := by
    ext w
    by_cases h' : w ∈ A n <;> norm_num [Y,h']
  simp only [he] at hh
  norm_num [measureReal_def] at hh
  exact hh

end Econometrics.Statistics
