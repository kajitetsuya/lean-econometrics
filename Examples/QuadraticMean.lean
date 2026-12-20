module

import Econometrics.Statistics.Sampling.LikelihoodGaussian
import Econometrics.Statistics.Sampling.LocalLikelihood
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter unitInterval
open scoped ENNReal Topology BigOperators

namespace Econometrics.Examples

noncomputable section

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private def reference : Measure Bool := bernoulliMeasure true false half

local instance : IsProbabilityMeasure reference := by unfold reference; infer_instance

private def signal (b : Bool) : ℝ := if b then 1 else -1

private def root (t : Fin 1 → ℝ) (b : Bool) : ℝ :=
  |Real.cos (t 0) + signal b * Real.sin (t 0)|

private theorem integral_reference (f : Bool → ℝ) :
    (∫ b, f b ∂reference) = (f true + f false) / 2 := by
  rw [reference, integral_bernoulliMeasure]
  change (1 / 2 : ℝ) * f true + (1 - 1 / 2) * f false = _
  ring

private theorem root_memLp (t : Fin 1 → ℝ) : MemLp (root t) 2 reference := by
  refine memLp_of_bounded (a := 0) (b := root t true + root t false)
    (Eventually.of_forall fun b ↦ ?_) (measurable_of_finite _).aestronglyMeasurable 2
  refine ⟨abs_nonneg _, ?_⟩
  cases b
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · exact le_add_of_nonneg_right (abs_nonneg _)

/-- A binary model with density one at the reference coefficient. -/
private def binary : DominatedExperiment (Fin 1 → ℝ) Bool reference where
  root := root
  measurable_root _ := measurable_of_finite _
  root_nonneg _ _ := abs_nonneg _
  root_memLp := root_memLp
  integral_sq_root t := by
    rw [integral_reference]
    simp only [root, signal, ite_true, Bool.false_eq_true, ite_false, neg_one_mul, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (t 0)]

private def score (_ : Fin 1) (b : Bool) : ℝ := 2 * signal b

private def indicator (b : Bool) (x : Bool) : ℝ := if x = b then 1 else 0

private theorem indicator_memLp (b : Bool) : MemLp (indicator b) 2 reference := by
  refine memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun x ↦ ?_)
    (measurable_of_finite _).aestronglyMeasurable 2
  unfold indicator
  split <;> simp

private def basisLp (b : Bool) : Lp ℝ 2 reference :=
  (indicator_memLp b).toLp (indicator b)

private theorem basisLp_ae (b : Bool) : basisLp b =ᵐ[reference] indicator b :=
  (indicator_memLp b).coeFn_toLp

private def proj : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0

private def binaryDerivative : (Fin 1 → ℝ) →L[ℝ] Lp ℝ 2 reference :=
  proj.smulRight (basisLp true) - proj.smulRight (basisLp false)

private theorem rootLp_decompose (t : Fin 1 → ℝ) :
    binary.rootLp t = root t true • basisLp true + root t false • basisLp false := by
  apply Lp.ext
  filter_upwards [binary.rootLp_ae_eq t, basisLp_ae true, basisLp_ae false,
    Lp.coeFn_add (root t true • basisLp true) (root t false • basisLp false),
    Lp.coeFn_smul (root t true) (basisLp true), Lp.coeFn_smul (root t false) (basisLp false)]
    with b hr ht hf hadd hst hsf
  rw [hr, hadd]
  simp only [Pi.add_apply]
  rw [hst, hsf]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ht, hf]
  change root t b = _
  cases b <;> simp [indicator]

private theorem hasFDerivAt_root (b : Bool) :
    HasFDerivAt (fun t ↦ root t b) (signal b • proj) 0 := by
  let r : ℝ → ℝ := fun x ↦ Real.cos x + signal b * Real.sin x
  have hr : HasDerivAt r (signal b) 0 := by
    simpa only [Real.sin_zero, neg_zero, Real.cos_zero, mul_one, zero_add] using
      (Real.hasDerivAt_cos 0).fun_add ((Real.hasDerivAt_sin 0).const_mul (signal b))
  have ha : HasDerivAt (fun x ↦ |r x|) (signal b) 0 := by
    have hp : 0 < r 0 := by simp [r]
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < r x := hr.continuousAt.tendsto.eventually (lt_mem_nhds hp)
    exact hr.congr_of_eventuallyEq (hpos.mono fun _ hx ↦ abs_of_pos hx)
  have h := ha.hasFDerivAt.comp 0 proj.hasFDerivAt
  have hf : (fun t ↦ root t b) = (fun x ↦ |r x|) ∘ proj := rfl
  have hd : signal b • proj = ContinuousLinearMap.toSpanSingleton ℝ (signal b) ∘SL proj := by
    ext t
    change signal b * proj t = proj t * signal b
    ring
  rw [hf, hd]
  exact h

private def binaryDQM : QuadraticMeanDifferentiable binary 0 score where
  measurable_score _ := measurable_of_finite _
  derivative := binaryDerivative
  hasFDerivAt := by
    have h := ((hasFDerivAt_root true).smul_const (basisLp true)).fun_add
      ((hasFDerivAt_root false).smul_const (basisLp false))
    rw [show binary.rootLp =
      (fun t ↦ root t true • basisLp true + root t false • basisLp false) from
      funext rootLp_decompose]
    convert h using 1
    ext t
    simp [binaryDerivative, signal, sub_eq_add_neg, ContinuousLinearMap.smulRight_apply]
  derivative_ae_eq h := by
    change (h 0 • basisLp true - h 0 • basisLp false : Lp ℝ 2 reference)
      =ᵐ[reference] fun b ↦ directionalScore score h b * root 0 b / 2
    filter_upwards [Lp.coeFn_sub (h 0 • basisLp true) (h 0 • basisLp false),
      Lp.coeFn_smul (h 0) (basisLp true), Lp.coeFn_smul (h 0) (basisLp false),
      basisLp_ae true, basisLp_ae false] with b hd ht hf hbt hbf
    rw [hd]
    simp only [Pi.sub_apply]
    rw [ht, hf]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hbt, hbf]
    cases b <;> simp [directionalScore, score, signal, root, indicator]
    all_goals ring

private theorem binary_law_at_zero : binary.law 0 = reference := by
  have h : binary.density 0 = (1 : Bool → ℝ≥0∞) := by
    funext b
    simp [DominatedExperiment.density, binary, root]
  rw [DominatedExperiment.law, h, withDensity_one]

/-- At the fair-coin law the score is centered and has information four. -/
private theorem binary_information : QuadraticMeanDifferentiable.directionalInformation binary 0 score
    (fun _ ↦ 1) = 4 := by
  rw [QuadraticMeanDifferentiable.directionalInformation, binary_law_at_zero, integral_reference]
  norm_num [directionalScore, score, signal]

example : (∫ b, directionalScore score (fun _ ↦ 1) b ∂(binary.law 0)) = 0 :=
  binaryDQM.integral_directionalScore_eq_zero _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

example (X : ℕ → Ω → Bool) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) reference P) :
    TendstoInMeasure P (fun n z ↦ localLogLikelihood binary 0 (fun _ ↦ 1) X n z -
      centralSequence score X n z 0 + 2) atTop (fun _ ↦ 0) := by
  have h := binaryDQM.localLogLikelihood_lan (fun _ ↦ 1) X hInd
    (fun i ↦ binary_law_at_zero.symm ▸ hLaw i)
  norm_num [binary_information] at h
  exact h

example (X : ℕ → Ω → Bool) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) reference P) :
    TendstoInDistribution (fun n z ↦ centralSequence score X n z 0)
      atTop id (fun _ ↦ P) (gaussianReal 0 4) := by
  have h := binaryDQM.directionalCentralSequence_clt (fun _ ↦ 1) X hInd
    (fun i ↦ binary_law_at_zero.symm ▸ hLaw i)
  norm_num [binary_information] at h
  exact h

example (X : ℕ → Ω → Bool) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) reference P) :
    TendstoInMeasure P (fun (n : ℕ) z ↦
      llr (Measure.pi fun _ : Fin n ↦ binary.law (localParameter 0 (fun _ ↦ 1) n))
        (Measure.pi fun _ : Fin n ↦ binary.law 0) (fun i ↦ X i z) -
      centralSequence score X n z 0 + 2) atTop (fun _ ↦ 0) := by
  have h := binaryDQM.localProductLogLikelihood_lan (fun _ ↦ 1) X hInd
    (fun i ↦ binary_law_at_zero.symm ▸ hLaw i)
  norm_num [binary_information] at h
  exact h

example (X : ℕ → Ω → Bool) (n : ℕ) (z : Ω) :
    localLogLikelihood binary 0 0 X n z = 0 :=
  localLogLikelihood_zero_shift _ _ _ _ _

end

end Econometrics.Examples
