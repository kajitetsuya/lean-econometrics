module

public import Econometrics.Statistics.Sampling.LikelihoodScore
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Joint Gaussian limit of the likelihood central sequence -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix RealInnerProductSpace ProbabilityTheory

namespace Econometrics.QuadraticMeanDifferentiable

variable {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {ν : Measure Ω} {P : Measure S} [IsProbabilityMeasure P]
  {E : DominatedExperiment (Fin d → ℝ) Ω ν} {θ₀ : Fin d → ℝ} {s : Fin d → Ω → ℝ}

omit [MeasurableSpace S] in
theorem memLp_scoreCoordinate (D : QuadraticMeanDifferentiable E θ₀ s) (j : Fin d) :
    MemLp (s j) 2 (E.law θ₀) := by
  have h := D.memLp_directionalScore (fun k ↦ if k = j then 1 else 0)
  refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) h
  simp [directionalScore, ite_mul]

omit [MeasurableSpace S] in
theorem directionalInformation_eq_quadraticForm
    (D : QuadraticMeanDifferentiable E θ₀ s) (h : Fin d → ℝ) :
    directionalInformation E θ₀ s h = h ⬝ᵥ ((informationMatrix E θ₀ s) *ᵥ h) := by
  let P₀ := E.law θ₀
  have hterm (j k : Fin d) :
      Integrable (fun x ↦ h j * h k * (s j x * s k x)) P₀ :=
    ((D.memLp_scoreCoordinate j).integrable_mul (D.memLp_scoreCoordinate k)).const_mul _
  unfold directionalInformation
  have hr (x : Ω) : directionalScore s h x ^ 2 =
      ∑ k, ∑ j, h j * h k * (s j x * s k x) := by
    unfold directionalScore
    rw [pow_two, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  simp_rw [hr]
  rw [integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm j k)),
    Matrix.dot_mulVec_eq_sum_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hterm j k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, informationMatrix]
  ring

omit [MeasurableSpace S] in
theorem informationMatrix_posSemidef (D : QuadraticMeanDifferentiable E θ₀ s) :
    (informationMatrix E θ₀ s).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (informationMatrix E θ₀ s)ᴴ = informationMatrix E θ₀ s
    ext j k
    simp [informationMatrix, mul_comm]
  · intro h
    rw [show star h = h by ext i; simp, ← D.directionalInformation_eq_quadraticForm]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)

/-- The whole central sequence converges to a centered Gaussian with the information
matrix as covariance, including when the information matrix is singular. -/
theorem centralSequence_clt (D : QuadraticMeanDifferentiable E θ₀ s) (X : ℕ → S → Ω)
    (hInd : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (E.law θ₀) P) :
    TendstoInDistribution (fun n z ↦ WithLp.toLp 2 (centralSequence s X n z)) atTop id
      (fun _ ↦ P) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (informationMatrix E θ₀ s)) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (informationMatrix E θ₀ s)
  let C := fun n z ↦ WithLp.toLp 2 (centralSequence s X n z)
  apply MeasureTheory.TendstoInDistribution.of_inner (P' := G) measurable_id.aemeasurable
  · intro n
    apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp_aemeasurable
    apply aemeasurable_pi_iff.2
    intro j
    exact (Finset.aemeasurable_fun_sum _ (fun i _ ↦
      (D.measurable_score j).comp_aemeasurable (hLaw i).aemeasurable)).const_mul _
  · intro t
    let h := WithLp.ofLp t
    have hclt := D.directionalCentralSequence_clt h X hInd hLaw
    let f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ t
    have hm : (∫ z, f z ∂G) = 0 := by
      change (∫ z, f (id z) ∂G) = 0
      rw [f.integral_comp_comm (μ := G) (φ := id) IsGaussian.integrable_id,
        integral_id_multivariateGaussian']
      simp
    have hv : Var[f; G] = directionalInformation E θ₀ s h := by
      change Var[fun x ↦ ⟪t, x⟫; G] = _
      rw [← covarianceBilin_self IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian D.informationMatrix_posSemidef,
        D.directionalInformation_eq_quadraticForm]
    have hG : G.map f = gaussianReal 0 (directionalInformation E θ₀ s h).toNNReal := by
      rw [IsGaussian.map_eq_gaussianReal f, hm, hv]
    have hf : (fun z ↦ ⟪id z, t⟫) = f := by ext z; simp [f, innerSL_apply_apply, real_inner_comm]
    rw [hf]
    have heq (n : ℕ) (z : S) : ⟪C n z, t⟫ = ∑ j, h j * centralSequence s X n z j := by
      simp [PiLp.inner_apply, h, C, mul_comm, RCLike.inner_apply]
    refine ⟨fun n ↦ (hclt.forall_aemeasurable n).congr
      (Eventually.of_forall (fun z ↦ (heq n z).symm)), f.continuous.measurable.aemeasurable, ?_⟩
    have hp : (G.map f).toProbabilityMeasure =
        ((gaussianReal 0 (directionalInformation E θ₀ s h).toNNReal).map id).toProbabilityMeasure := by
      apply Subtype.ext
      exact hG.trans Measure.map_id.symm
    rw [hp]
    refine hclt.tendsto.congr (fun n ↦ ?_)
    apply Subtype.ext
    exact congrArg (fun g : S → ℝ ↦ P.map g) (funext (fun z ↦ (heq n z).symm))

end Econometrics.QuadraticMeanDifferentiable
