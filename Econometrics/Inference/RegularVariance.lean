module

public import Econometrics.Statistics.Sampling.LikelihoodTransfer
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A regular-estimator bound on a Gaussian path

Local scalar variance consequence in the setting of van der Vaart (1998),
Theorem 25.20. Use the second moment of a finite likelihood ratio and
let the shift decrease to zero. The limit statistic can have a nonzero mean
and need not be jointly Gaussian with the score. This argument does not
establish a convolution theorem.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory ENNReal

namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z Y : Ω → ℝ} {d : ℝ}

private theorem normal_exp (hY : HasLaw Y (gaussianReal 0 1) μ) (t : ℝ) :
    Integrable (fun w => Real.exp (t * Y w)) μ ∧
    (∫ w, Real.exp (t * Y w) ∂μ) = Real.exp (t^2/2) := by
  have he : mgf Y μ t = Real.exp (t^2/2) := by simp [mgf_gaussianReal hY]
  exact ⟨mgf_pos_iff.mp (by rw [he]; exact Real.exp_pos _),he⟩

private theorem weight_moments (hY : HasLaw Y (gaussianReal 0 1) μ) (t : ℝ) :
    let W := fun w => Real.exp (t*Y w - t^2/2)
    MemLp W 2 μ ∧ μ[W] = 1 ∧ Var[W;μ] = Real.exp (t^2) - 1 := by
  intro W
  have hw : AEMeasurable W μ := by
    have := hY.aemeasurable
    unfold W
    fun_prop
  have h₁ : μ[W] = 1 := by
    unfold W
    simp_rw [Real.exp_sub]
    rw [integral_div,(normal_exp hY t).2,div_self (Real.exp_pos _).ne']
  have he (w : Ω) : W w ^ 2 = Real.exp (2*t*Y w) / Real.exp (t^2) := by
    unfold W
    rw [sq,← Real.exp_add,← Real.exp_sub]
    congr 1
    ring
  have h₂ : MemLp W 2 μ := by
    rw [memLp_two_iff_integrable_sq hw.aestronglyMeasurable]
    simp_rw [he]
    exact (normal_exp hY (2*t)).1.div_const _
  refine ⟨h₂,h₁,?_⟩
  rw [variance_eq_sub h₂,h₁,one_pow]
  simp only [Pi.pow_apply,he]
  rw [integral_div,(normal_exp hY (2*t)).2,← Real.exp_sub,
    show (2*t)^2/2 - t^2 = t^2 by ring]

private theorem tilted_covariance (hZ : Measurable Z) (hi : MemLp Z 2 μ)
    (hY : HasLaw Y (gaussianReal 0 1) μ) (t : ℝ)
    (h : (μ.withDensity (fun w => ENNReal.ofReal (Real.exp (t*Y w - t^2/2)))).map Z =
      μ.map (fun w => Z w + t*d)) :
    cov[Z,fun w => Real.exp (t*Y w - t^2/2);μ] = t*d := by
  let W := fun w => Real.exp (t*Y w - t^2/2)
  have hw : AEMeasurable W μ := by
    have := hY.aemeasurable
    unfold W
    fun_prop
  have he := congrArg (fun ν : Measure ℝ => ∫ x, id x ∂ν) h
  rw [integral_map hZ.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (hZ.add_const _).aemeasurable measurable_id.aestronglyMeasurable] at he
  change (∫ w, Z w ∂μ.withDensity (fun w => ENNReal.ofReal (W w))) =
    (∫ w, Z w + t*d ∂μ) at he
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_add (hi.integrable one_le_two)
    (integrable_const _),integral_const,probReal_univ,one_smul] at he
  simp only [W, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    mul_comm _ (Z _)] at he
  obtain ⟨h₂,h₁,_⟩ := weight_moments hY t
  rw [covariance_eq_sub hi h₂,h₁,mul_one]
  simp only [Pi.mul_apply]
  rw [he,add_sub_cancel_left]

private theorem variance_step (hZ : Measurable Z) (hi : MemLp Z 2 μ)
    (hY : HasLaw Y (gaussianReal 0 1) μ) (t : ℝ)
    (h : (μ.withDensity (fun w => ENNReal.ofReal (Real.exp (t*Y w - t^2/2)))).map Z =
      μ.map (fun w => Z w + t*d)) :
    2*d^2*t^2 ≤ Var[Z;μ]*t^2 + d^2*(Real.exp (t^2)-1) := by
  let W := fun w => Real.exp (t*Y w - t^2/2)
  obtain ⟨hw,_,hv⟩ := weight_moments hY t
  have hn := variance_nonneg ((fun w => t * Z w) - (fun w => d * W w)) μ
  rw [variance_sub (hi.const_mul t) (hw.const_mul d),variance_const_mul,
    variance_const_mul,covariance_const_mul_left,covariance_const_mul_right] at hn
  rw [tilted_covariance hZ hi hY t h,hv] at hn
  linarith

/-- On a unit-information Gaussian path, the variance of any square-integrable
regular limit dominates the squared derivative. Even positive shifts suffice.
Local scalar bound for van der Vaart (1998), Theorem 25.20. -/
theorem variance_lower_of_gaussian_tilts (hZ : Measurable Z) (hi : MemLp Z 2 μ)
    (hY : HasLaw Y (gaussianReal 0 1) μ)
    (h : ∀ t : ℝ, 0 < t →
      (μ.withDensity (fun w => ENNReal.ofReal (Real.exp (t*Y w - t^2/2)))).map Z =
        μ.map (fun w => Z w + t*d)) :
    d^2 ≤ Var[Z;μ] := by
  have ht : Tendsto (fun u : ℝ => u⁻¹ * (Real.exp u - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add,Real.exp_zero,smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have hs : 2*d^2 ≤ Var[Z;μ] + d^2 * 1 := by
    refine ge_of_tendsto ((ht.const_mul (d^2)).const_add Var[Z;μ]) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : 0 < u := hu
    have hr := Real.sqrt_pos.mpr hp
    have hv := variance_step hZ hi hY _ (h _ hr)
    rw [Real.sq_sqrt hp.le] at hv
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [add_mul,mul_assoc (d^2),mul_right_comm u⁻¹,inv_mul_cancel₀ hp.ne',one_mul]
    exact hv
  linarith


/-- Apply likelihood transfer to any limiting statistic satisfying the regular
shift restriction under the alternatives. Joint null convergence with each
likelihood ratio is required, but a joint normal law and an influence expansion
are unnecessary. The conclusion concerns the variance of Z, not convergence
of estimator variances. Local scalar consequence for van der Vaart (1998),
Theorems 6.6 and 25.20. -/
theorem variance_lower_of_regular_limit
    {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)]
    {P : (n : ℕ) → Measure (T n)} [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → T n → ℝ) (hx : ∀ n, Measurable (X n))
    (hZ : Measurable Z) (hi : MemLp Z 2 μ)
    (hy : Measurable Y) (hY : HasLaw Y (gaussianReal 0 1) μ)
    (R : ℝ → (n : ℕ) → Measure (T n)) [∀ t n, IsProbabilityMeasure (R t n)]
    (L : ℝ → (n : ℕ) → T n → ℝ)
    (hl : ∀ t : ℝ, 0 < t → ∀ n, Measurable (L t n))
    (hn : ∀ t : ℝ, 0 < t → ∀ n, 0 ≤ᵐ[P n] L t n)
    (hr : ∀ t : ℝ, 0 < t → ∀ n, (P n).withDensity (fun w => ENNReal.ofReal (L t n w)) ≤ R t n)
    (hj : ∀ t : ℝ, 0 < t → TendstoInDistribution (fun n w => (X n w, L t n w)) atTop
      (fun w => (Z w,Real.exp (t*Y w - t^2/2))) P μ)
    (hreg : ∀ t : ℝ, 0 < t → TendstoInDistribution X atTop (fun w => Z w + t*d) (R t) μ) :
    d^2 ≤ Var[Z;μ] := by
  apply variance_lower_of_gaussian_tilts hZ hi hY
  intro t ht
  let W := fun w => Real.exp (t*Y w - t^2/2)
  let Q := μ.withDensity (fun w => ENNReal.ofReal (W w))
  have : IsProbabilityMeasure Q := by
    constructor
    obtain ⟨hw,hu,_⟩ := weight_moments hY t
    rw [show Q = μ.withDensity (fun w => ENNReal.ofReal (W w)) from rfl,
      withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw.integrable one_le_two)
        (ae_of_all _ (fun _ => (Real.exp_pos _).le)),hu,ENNReal.ofReal_one]
  have hW : Measurable W := by unfold W; fun_prop
  have H := tendstoInDistribution_likelihoodTransfer (Q := Q) hx (hl t ht) hZ hW (hn t ht)
    (ae_of_all _ fun _ => (Real.exp_pos _).le) (hr t ht) rfl (hj t ht)
  exact tendstoInDistribution_unique X H (hreg t ht)

end Econometrics.Statistics

