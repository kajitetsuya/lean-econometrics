module

public import Econometrics.Statistics.Sampling.QuadraticMean
public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.Ring

/-! # The likelihood central sequence and its one-dimensional projections -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology BigOperators

namespace Econometrics

noncomputable def localScale (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

variable {d : ℕ} {Ω S : Type*}

/-- The normalized sum of the finite-dimensional scores. -/
noncomputable def centralSequence (s : Fin d → Ω → ℝ) (X : ℕ → S → Ω) (n : ℕ)
    (z : S) : Fin d → ℝ :=
  fun j ↦ localScale n * ∑ i ∈ Finset.range n, s j (X i z)

theorem directionalScore_centralSequence (s : Fin d → Ω → ℝ) (h : Fin d → ℝ)
    (X : ℕ → S → Ω) (n : ℕ) (z : S) :
    ∑ j, h j * centralSequence s X n z j =
      localScale n * ∑ i ∈ Finset.range n, directionalScore s h (X i z) := by
  simp only [centralSequence, directionalScore, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

namespace QuadraticMeanDifferentiable

variable [MeasurableSpace Ω] [MeasurableSpace S]
  {ν : Measure Ω} {P : Measure S} [IsProbabilityMeasure P]
  {E : DominatedExperiment (Fin d → ℝ) Ω ν} {θ₀ : Fin d → ℝ} {s : Fin d → Ω → ℝ}

/-- The central sequence projected in a fixed direction converges to the Gaussian
with the corresponding directional information as variance, including variance zero. -/
theorem directionalCentralSequence_clt (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) (X : ℕ → S → Ω) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (E.law θ₀) P) :
    TendstoInDistribution (fun n z ↦ ∑ j, h j * centralSequence s X n z j)
      atTop id (fun _ ↦ P) (gaussianReal 0 (directionalInformation E θ₀ s h).toNNReal) := by
  let Y : ℕ → S → ℝ := fun i z ↦ directionalScore s h (X i z)
  have hYlaw (i : ℕ) : HasLaw (Y i) ((E.law θ₀).map (directionalScore s h)) P :=
    (⟨(D.measurable_directionalScore h).aemeasurable, rfl⟩ :
      HasLaw (directionalScore s h) ((E.law θ₀).map (directionalScore s h))
        (E.law θ₀)).fun_comp (hLaw i)
  have hYlp : MemLp (Y 0) 2 P := (hLaw 0).memLp_fun_comp (D.memLp_directionalScore h)
  have hMean : (∫ z, Y 0 z ∂P) = 0 := by
    exact ((hLaw 0).integral_comp
      (D.measurable_directionalScore h).aestronglyMeasurable).trans
      (D.integral_directionalScore_eq_zero h)
  have hVar : Var[Y 0; P] = directionalInformation E θ₀ s h := by
    rw [variance_of_integral_eq_zero hYlp.aemeasurable hMean, directionalInformation]
    exact (hLaw 0).integral_comp
      ((D.measurable_directionalScore h).pow_const 2).aestronglyMeasurable
  have hIdent (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ⟨(hYlaw i).aemeasurable, (hYlaw 0).aemeasurable,
      (hYlaw i).map_eq.trans (hYlaw 0).map_eq.symm⟩
  have hYind : iIndepFun Y P := hInd.comp (fun _ ↦ directionalScore s h)
    (fun _ ↦ D.measurable_directionalScore h)
  have hLimit := HasLaw.id (μ := gaussianReal 0 ((Var[Y 0; P]).toNNReal))
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hLimit hYlp hYind hIdent
  simpa only [directionalScore_centralSequence, Y, localScale, hMean, mul_zero, sub_zero, hVar] using h

end QuadraticMeanDifferentiable

end Econometrics
