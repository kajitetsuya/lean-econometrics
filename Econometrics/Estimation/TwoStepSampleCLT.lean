module

public import Econometrics.Estimation.TwoStepSample
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Joint score CLT for the overidentified IV model

The two coordinates are dependent. A projected scalar CLT for every linear
combination, followed by Cramér–Wold, identifies the full Gaussian limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ProbabilityTheory RealInnerProductSpace

noncomputable section
namespace Econometrics.Estimation.TwoStepSample

def score (b : Bool × Bool) : Fin 2 → ℝ := fun j => Z b j * ε b

theorem score_covariance : scoreCovariance pairLaw score = V := by
  ext i j
  change cov[fun b => Z b i * ε b, fun b => Z b j * ε b; pairLaw] = V i j
  rw [covariance_eq_sub (record_memLp _ 2) (record_memLp _ 2), score_mean, zero_mul, sub_zero,
    ← score_second]
  exact integral_congr_ae (ae_of_all _ fun b => by simp only [Pi.mul_apply]; ring)

theorem projected_mean (u : Fin 2 → ℝ) :
    (∫ b, u ⬝ᵥ score b ∂pairLaw) = 0 := by
  rw [pair_mean]
  norm_num [dotProduct, Fin.sum_univ_two, score, Z, ε, scalarIVSign]

theorem projected_variance (u : Fin 2 → ℝ) :
    Var[fun b => u ⬝ᵥ score b; pairLaw] = u ⬝ᵥ (V *ᵥ u) := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, projected_mean, pair_mean]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, V, score, Z, ε, scalarIVSign]
  ring

theorem V_posSemidef : V.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change Vᴴ = V
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V]
  · intro u
    rw [show star u = u by ext; simp, ← projected_variance]
    exact variance_nonneg _ _

abbrev GaussianSpace := EuclideanSpace ℝ (Fin 2)

def G : Measure GaussianSpace := multivariateGaussian 0 V
instance : IsProbabilityMeasure G := by unfold G; infer_instance
instance : IsGaussian G := by unfold G; infer_instance

def S : GaussianSpace → Fin 2 → ℝ := WithLp.ofLp

theorem S_gaussian : HasGaussianLaw S G :=
  IsGaussian.hasGaussianLaw_id.map_fun
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap

theorem S_covariance : scoreCovariance G S = V := by
  ext i j
  exact covariance_eval_multivariateGaussian V_posSemidef i j

theorem S_mean (i : Fin 2) : (∫ z, S z i ∂G) = 0 := by
  let F : GaussianSpace →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ z, F (id z) ∂G) = 0
  rw [F.integral_comp_comm (μ := G) IsGaussian.integrable_id]
  simp [G]

def normalizedScore (n : ℕ) (ω : Sample) : Fin 2 → ℝ :=
  fun i => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, score (ω k) i

theorem normalizedScore_measurable (n : ℕ) : Measurable (normalizedScore n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (Finset.measurable_sum _ (fun k _ =>
    (measurable_of_finite (fun b => score b i)).comp (measurable_pi_apply k))).const_mul _

private theorem projected_eq (t : GaussianSpace) (n : ℕ) (ω : Sample) :
    ⟪WithLp.toLp 2 (normalizedScore n ω),t⟫ =
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, WithLp.ofLp t ⬝ᵥ score (ω i) := by
  simp only [PiLp.inner_apply, normalizedScore, RCLike.inner_apply, conj_trivial, dotProduct,
    Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The randomness is the infinite product sample itself, and the projected
Gaussian variance is calculated at the primitive four-point law. -/
theorem normalizedScore_clt :
    TendstoInDistribution normalizedScore atTop S (fun _ => law) G := by
  let C := fun n ω => WithLp.toLp 2 (normalizedScore n ω)
  have h : TendstoInDistribution C atTop id (fun _ => law) G := by
    apply MeasureTheory.TendstoInDistribution.of_inner (P' := G) measurable_id.aemeasurable
    · intro n
      exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp_aemeasurable
        (normalizedScore_measurable n).aemeasurable
    · intro t
      let u : Fin 2 → ℝ := WithLp.ofLp t
      let f (b : Bool × Bool) := u ⬝ᵥ score b
      let F : GaussianSpace →L[ℝ] ℝ := innerSL ℝ t
      let W (i : ℕ) (ω : Sample) := f (ω i)
      have hf := measurable_of_finite f
      have hm0 : ∫ ω, W 0 ω ∂law = 0 :=
        ((draw_law 0).integral_comp hf.aestronglyMeasurable).trans (projected_mean u)
      have hv : Var[W 0; law] = u ⬝ᵥ (V *ᵥ u) := by
        have hl := (draw_law 0).covariance_fun_comp hf.aemeasurable hf.aemeasurable
        have hW : AEMeasurable (W 0) law := hf.comp_aemeasurable (draw_law 0).aemeasurable
        change cov[W 0,W 0; law] = cov[f,f; pairLaw] at hl
        rw [covariance_self hW, covariance_self hf.aemeasurable] at hl
        exact hl.trans (projected_variance u)
      have hFmean : ∫ z, F z ∂G = 0 := by
        change (∫ z, F (id z) ∂G) = 0
        rw [F.integral_comp_comm (μ := G) IsGaussian.integrable_id]
        simp [G]
      have hFvar : Var[F; G] = u ⬝ᵥ (V *ᵥ u) := by
        change Var[fun z : GaussianSpace => ⟪t,z⟫; multivariateGaussian (0 : GaussianSpace) V] = _
        rw [← covarianceBilin_self IsGaussian.memLp_two_id,
          covarianceBilin_multivariateGaussian V_posSemidef]
      have hF : HasLaw F (gaussianReal 0 (Var[W 0; law]).toNNReal) G := by
        refine ⟨F.continuous.measurable.aemeasurable, ?_⟩
        rw [IsGaussian.map_eq_gaussianReal F, hFmean, hFvar, hv]
      have hScalar := tendstoInDistribution_inv_sqrt_mul_sum_sub hF
        ((draw_law 0).memLp_fun_comp (record_memLp f 2))
        (draw_indep.comp (fun _ => f) (fun _ => hf))
        (fun i => ((draw_law i).identDistrib (draw_law 0)).comp hf)
      have hFEq : (fun z ↦ ⟪id z,t⟫) = F := by ext z; simp [F,innerSL_apply_apply,real_inner_comm]
      rw [hFEq]
      convert hScalar using 1
      funext n ω
      change ⟪WithLp.toLp 2 (normalizedScore n ω),t⟫ =
        (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, W i ω) - n * (∫ z, W 0 z ∂law))
      rw [projected_eq,hm0,mul_zero,sub_zero]
  have ht := h.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  simpa only [Function.comp_def, C, WithLp.ofLp_toLp, id_eq, S] using ht

theorem score_identity (β : ℝ) (n : ℕ) (ω : Sample) :
    Real.sqrt n • (q β n ω - A n ω *ᵥ (fun _ => β)) = normalizedScore n ω := by
  ext i
  have he : q β n ω i - (A n ω *ᵥ fun _ => β) i =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, score (ω k) i := by
    simp only [q, A, avg, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    unfold score Y
    ring
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he, normalizedScore]
  by_cases hn : n = 0
  · simp [hn]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem scoreCLT (β : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (q β n ω - A n ω *ᵥ (fun _ => β)))
      atTop S (fun _ => law) G := by
  simp_rw [score_identity]
  exact normalizedScore_clt

end Econometrics.Estimation.TwoStepSample
