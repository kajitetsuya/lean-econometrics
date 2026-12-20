module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Observed experiments and finite product likelihoods
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Econometrics

/-- A family of laws on an underlying sample space with a common observed record. -/
structure Experiment (Θ Ω 𝓧 : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝓧] where
  law : Θ → Measure Ω
  probability : ∀ θ, IsProbabilityMeasure (law θ)
  observe : Ω → 𝓧
  measurable_observe : Measurable observe

namespace Experiment

variable {Θ Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]

/-- The law of the observable record at a given parameter. -/
noncomputable def observedLaw (E : Experiment Θ Ω 𝓧) (θ : Θ) : Measure 𝓧 :=
  (E.law θ).map E.observe

instance (E : Experiment Θ Ω 𝓧) (θ : Θ) : IsProbabilityMeasure (E.observedLaw θ) := by
  let := E.probability θ
  unfold observedLaw
  infer_instance

theorem observedLaw_apply (E : Experiment Θ Ω 𝓧) (θ : Θ) {s : Set 𝓧}
    (hs : MeasurableSet s) : E.observedLaw θ s = E.law θ (E.observe ⁻¹' s) :=
  Measure.map_apply E.measurable_observe hs

theorem observedLaw_eq_pi_of_iIndepFun {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (E : Experiment Θ Ω (∀ i, X i)) (θ : Θ)
    (hind : iIndepFun (fun i ω ↦ E.observe ω i) (E.law θ)) :
    E.observedLaw θ = Measure.pi (fun i ↦ (E.law θ).map (fun ω ↦ E.observe ω i)) :=
  hind.map_fun_eq_pi_map (fun i ↦ ((measurable_pi_apply i).comp E.measurable_observe).aemeasurable)

end Experiment

section Product

variable {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Coordinatewise densities specify a version of the density of the product of finite laws. -/
theorem pi_withDensity_eq (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsFiniteMeasure ((ν i).withDensity (f i))] :
    Measure.pi (fun i ↦ (ν i).withDensity (f i)) =
      (Measure.pi ν).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  let g : ∀ i, X i → ℝ≥0∞ := fun i ↦ (s i).indicator (f i)
  have hg : ∀ i, Measurable (g i) := fun i ↦ (hf i).indicator (hs i)
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ (fun i _ ↦ hs i)),
    ← lintegral_indicator (MeasurableSet.pi Set.countable_univ (fun i _ ↦ hs i))]
  calc
    _ = ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi ν) := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hx]
        apply Finset.prod_congr rfl
        intro i _
        exact (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
      · rw [Set.indicator_of_notMem hx]
        have hn : ∃ i, x i ∉ s i := by
          simpa only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] using hx
        obtain ⟨i, hi⟩ := hn
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
    _ = ∏ i, ∫⁻ x, g i (x i) ∂(Measure.pi ν) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
        (iIndepFun_pi (fun i ↦ (hg i).aemeasurable))
        (fun i ↦ (hg i).comp (measurable_pi_apply i))
    _ = ∏ i, (ν i).withDensity (f i) (s i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← lintegral_map (hg i) (measurable_pi_apply i), Measure.pi_map_eval,
        withDensity_apply _ (hs i), lintegral_indicator (hs i)]
      simp

/-- The finite-product Radon–Nikodym derivative under coordinatewise domination. -/
theorem rnDeriv_pi (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    (Measure.pi μ).rnDeriv (Measure.pi ν) =ᵐ[Measure.pi ν]
      (fun x ↦ ∏ i, (μ i).rnDeriv (ν i) (x i)) := by
  let f := fun i ↦ (μ i).rnDeriv (ν i)
  have hf : ∀ i, Measurable (f i) := fun i ↦ Measure.measurable_rnDeriv _ _
  have heq : (fun i ↦ (ν i).withDensity (f i)) = μ :=
    funext fun i ↦ Measure.withDensity_rnDeriv_eq _ _ (h i)
  have (i : ι) : IsFiniteMeasure ((ν i).withDensity (f i)) := by
    rw [congrFun heq i]
    infer_instance
  have hp : Measure.pi μ = (Measure.pi ν).withDensity (fun x ↦ ∏ i, f i (x i)) := by
    exact (congrArg Measure.pi heq).symm.trans (pi_withDensity_eq ν f hf)
  rw [hp]
  exact Measure.rnDeriv_withDensity _ (Finset.measurable_prod _ (fun i _ ↦
    (hf i).comp (measurable_pi_apply i)))

/-- The log of the product density is additive when the factors are positive and finite. -/
theorem log_productDensity (f : ι → ℝ≥0∞) (hpos : ∀ i, f i ≠ 0)
    (hfin : ∀ i, f i ≠ ∞) :
    Real.log (∏ i, f i).toReal = ∑ i, Real.log (f i).toReal := by
  rw [ENNReal.toReal_prod]
  exact Real.log_prod (fun i _ ↦ (ENNReal.toReal_pos (hpos i) (hfin i)).ne')

/-- The real log likelihood ratio is additive on records with positive, finite factors. -/
theorem llr_pi_of_positive (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    ∀ᵐ x ∂(Measure.pi ν),
      (∀ i, (μ i).rnDeriv (ν i) (x i) ≠ 0) →
      llr (Measure.pi μ) (Measure.pi ν) x = ∑ i, llr (μ i) (ν i) (x i) := by
  have hfin : ∀ᵐ x ∂(Measure.pi ν), ∀ i, (μ i).rnDeriv (ν i) (x i) ≠ ∞ :=
    ae_all_iff.2 (fun i ↦ Measure.tendsto_eval_ae_ae (μ := ν)
      ((Measure.rnDeriv_lt_top (μ i) (ν i)).mono fun _ hlt ↦ hlt.ne))
  filter_upwards [rnDeriv_pi μ ν h, hfin] with x hx hxfin hxpos
  change Real.log ((Measure.pi μ).rnDeriv (Measure.pi ν) x).toReal =
    ∑ i, Real.log ((μ i).rnDeriv (ν i) (x i)).toReal
  rw [hx]
  exact log_productDensity _ hxpos hxfin

end Product

section Bernoulli

open unitInterval
open scoped NNReal

/-- Ratio of the Bernoulli cell masses, including either possible response. -/
noncomputable def bernoulliDensityRatio (p q : I) (b : Bool) : ℝ≥0∞ :=
  if b then (toNNReal p : ℝ≥0∞) / (toNNReal q : ℝ≥0∞)
  else (toNNReal (σ p) : ℝ≥0∞) / (toNNReal (σ q) : ℝ≥0∞)

theorem bernoulliMeasure_withDensity_ratio (p q : I)
    (hq0 : toNNReal q ≠ 0) (hq1 : toNNReal (σ q) ≠ 0) :
    (bernoulliMeasure true false q).withDensity (bernoulliDensityRatio p q) =
      bernoulliMeasure true false p := by
  have cancel (a b : ℝ≥0) (hb : b ≠ 0) :
      (b : ℝ≥0∞) * ((a : ℝ≥0∞) / (b : ℝ≥0∞)) = a := by
    rw [mul_comm, ENNReal.div_mul_cancel (by exact_mod_cast hb) ENNReal.coe_ne_top]
  simp only [bernoulliMeasure_def, withDensity_add_measure, ENNReal.smul_def,
    withDensity_smul_measure, dirac_withDensity,
    bernoulliDensityRatio, ite_true, Bool.false_eq_true, ite_false, smul_smul]
  rw [cancel _ _ hq0, cancel _ _ hq1]

theorem rnDeriv_bernoulliMeasure (p q : I)
    (hq0 : toNNReal q ≠ 0) (hq1 : toNNReal (σ q) ≠ 0) :
    (bernoulliMeasure true false p).rnDeriv (bernoulliMeasure true false q)
      =ᵐ[bernoulliMeasure true false q] bernoulliDensityRatio p q := by
  rw [← bernoulliMeasure_withDensity_ratio p q hq0 hq1]
  exact Measure.rnDeriv_withDensity _ (measurable_of_finite _)

end Bernoulli

end Econometrics
