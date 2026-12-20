module

import Econometrics.Statistics.Sampling.UStatistics
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # The sample variance kernel for binary observations -/

open MeasureTheory ProbabilityTheory Filter unitInterval
open scoped BigOperators Topology ProbabilityTheory NNReal

namespace Econometrics.Statistics.UStatistics.Examples

noncomputable section

private def law (p : I) : Measure Bool := bernoulliMeasure true false p

private instance (p : I) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

/-- Half the squared difference of two binary observations. -/
def binaryVarianceKernel (z : Fin 2 → Bool) : ℝ :=
  if z 0 = z 1 then 0 else 1 / 2

theorem binaryVarianceKernel_eq_sq (z : Fin 2 → Bool) :
    binaryVarianceKernel z = ((if z 0 then (1 : ℝ) else 0) -
      (if z 1 then 1 else 0)) ^ 2 / 2 := by
  cases h0 : z 0 <;> cases h1 : z 1 <;> norm_num [binaryVarianceKernel, h0, h1]

private theorem kernel_slice (i : Fin 2) (x : Bool) (y : Fin 1 → Bool) :
    binaryVarianceKernel (sectionAt i x y) = if x = y 0 then 0 else 1 / 2 := by
  fin_cases i
  · have h : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := by decide
    change binaryVarianceKernel (sectionAt (0 : Fin 2) x y) = _
    have h0 := sectionAt_same (0 : Fin 2) x y
    have h1 := sectionAt_other (0 : Fin 2) (0 : Fin 1) x y
    rw [h] at h1
    simp only [binaryVarianceKernel, h0, h1]
  · have h : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
    change binaryVarianceKernel (sectionAt (1 : Fin 2) x y) = _
    have h1 := sectionAt_same (1 : Fin 2) x y
    have h0 := sectionAt_other (1 : Fin 2) (0 : Fin 1) x y
    rw [h] at h0
    rw [binaryVarianceKernel, h0, h1]
    simp [eq_comm]

private theorem kernelMemLp (p : I) :
    MemLp binaryVarianceKernel 2 (Measure.pi fun _ : Fin 2 => law p) := by
  refine memLp_of_bounded (a := 0) (b := 1 / 2)
    (Eventually.of_forall fun z => ?_) (measurable_of_finite _).aestronglyMeasurable 2
  unfold binaryVarianceKernel
  split <;> norm_num

private theorem slice_mean (p : I) (i : Fin 2) (x : Bool) :
    (∫ y, binaryVarianceKernel (sectionAt i x y) ∂(Measure.pi fun _ : Fin 1 => law p)) =
      if x then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2 := by
  simp_rw [kernel_slice]
  have hmp := measurePreserving_eval (fun _ : Fin 1 => law p) (0 : Fin 1)
  let f (b : Bool) : ℝ := if x = b then 0 else 1 / 2
  change (∫ y : Fin 1 → Bool, f (y 0) ∂(Measure.pi fun _ : Fin 1 => law p)) = _
  rw [← integral_map hmp.measurable.aemeasurable, hmp.map_eq, law, integral_bernoulliMeasure]
  · cases x <;> simp [f] <;> ring
  · exact (measurable_of_finite f).aestronglyMeasurable

theorem kernel_mean (p : I) :
    (∫ z, binaryVarianceKernel z ∂(Measure.pi fun _ : Fin 2 => law p)) = (p : ℝ) * (1 - p) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Bool) (0 : Fin 2)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => law p) (0 : Fin 2)).symm e
  rw [← hmp.integral_comp' binaryVarianceKernel]
  have hI := hmp.integrable_comp_of_integrable ((kernelMemLp p).integrable (by norm_num))
  change (∫ z, (binaryVarianceKernel ∘ e.symm) z ∂((law p).prod (Measure.pi fun _ : Fin 1 => law p))) = _
  rw [integral_prod _ hI]
  change (∫ x, (∫ y, binaryVarianceKernel (sectionAt (0 : Fin 2) x y)
    ∂(Measure.pi fun _ : Fin 1 => law p)) ∂law p) = _
  simp_rw [slice_mean]
  rw [law, integral_bernoulliMeasure]
  simp
  ring

private theorem score_eval (p : I) (x : Bool) :
    linearScore (law p) binaryVarianceKernel x =
      (if x then 1 - (p : ℝ) else (p : ℝ)) - 2 * (p : ℝ) * (1 - p) := by
  have hp (i : Fin 2) : firstProjection (law p) binaryVarianceKernel i x =
      (if x then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2) - (p : ℝ) * (1 - p) := by
    unfold firstProjection
    rw [slice_mean p i x, kernel_mean p]
  unfold linearScore
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases x <;> simp <;> ring

private def third : I := ⟨1 / 3, by constructor <;> norm_num⟩
private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The unequal-probability binary law gives a strictly positive limiting variance. -/
theorem third_variance : Var[linearScore (law third) binaryVarianceKernel; law third] = 2 / 81 := by
  rw [variance_eq_integral (measurable_linearScore (measurable_of_finite _)).aemeasurable,
    integral_linearScore (measurable_of_finite _) (kernelMemLp third)]
  simp_rw [sub_zero, score_eval]
  rw [law, integral_bernoulliMeasure]
  norm_num [third]

/-- With equal probabilities both single-coordinate conditional means are the kernel mean. -/
theorem half_score_zero (x : Bool) : linearScore (law half) binaryVarianceKernel x = 0 := by
  rw [score_eval]
  cases x <;> norm_num [half]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- The ordinary sample variance for i.i.d. Bernoulli(1/3) has root-n Gaussian variance 2/81. -/
example (X : ℕ → Ω → Bool) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, μ.map (X i) = law third) (Z : Ω' → ℝ)
    (hZ : HasLaw Z (gaussianReal 0 (2 / 81)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (statistic (n := n) binaryVarianceKernel X ω - 2 / 9))
      atTop Z (fun _ => μ) μ' := by
  have h := statistic_tendstoInDistribution (μ' := μ') X hm hi hd (measurable_of_finite _) (kernelMemLp third) Z
  rw [third_variance] at h
  have hvar : (2 / 81 : ℝ).toNNReal = (2 / 81 : ℝ≥0) := by
    apply NNReal.coe_injective
    simp [Real.toNNReal_of_nonneg (by positivity : 0 ≤ (2 / 81 : ℝ))]
  have h' := h (hvar.symm ▸ hZ)
  have hmean : (∫ z, binaryVarianceKernel z ∂(Measure.pi fun _ : Fin 2 => law third)) = 2 / 9 := by
    rw [kernel_mean]
    norm_num [third]
  rwa [hmean] at h'

/-- In the symmetric binary law the root-n limit is the point mass at zero. -/
example (X : ℕ → Ω → Bool) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, μ.map (X i) = law half) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (statistic (n := n) binaryVarianceKernel X ω - 1 / 4))
      atTop (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ := by
  have hv : Var[linearScore (law half) binaryVarianceKernel; law half] = 0 := by
    have hzero : linearScore (law half) binaryVarianceKernel = 0 := funext half_score_zero
    rw [hzero]
    simp
  have h := statistic_tendstoInDistribution (μ' := μ) X hm hi hd (measurable_of_finite _) (kernelMemLp half)
    (fun _ : Ω => (0 : ℝ))
  rw [hv] at h
  have h' := h ⟨aemeasurable_const, by simp⟩
  have hmean : (∫ z, binaryVarianceKernel z ∂(Measure.pi fun _ : Fin 2 => law half)) = 1 / 4 := by
    rw [kernel_mean]
    norm_num [half]
  rwa [hmean] at h'

end

end Econometrics.Statistics.UStatistics.Examples



