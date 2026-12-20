module

public import Econometrics.Statistics.Sampling.Kalman
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean under a Gaussian likelihood tilt

Local calculation of the mean shift appearing in van der Vaart (1998),
Example 6.7 (Le Cam's third lemma). Differentiate the marginal MGF and
use independence of the linear projection residual. Singularity is allowed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem centered_mgf (h : HasGaussianLaw Y μ) (hy : μ[Y] = 0) :
    mgf Y μ = fun t => Real.exp (Var[Y;μ] * t ^ 2 / 2) := by
  have hl : HasLaw Y (gaussianReal 0 Var[Y;μ].toNNReal) μ :=
    ⟨h.aemeasurable,by rw [h.map_eq_gaussianReal,hy]⟩
  funext t
  rw [mgf_gaussianReal hl, Real.coe_toNNReal _ (variance_nonneg _ _), zero_mul, zero_add]

private theorem centered_exp_integrable (h : HasGaussianLaw Y μ) (hy : μ[Y] = 0) (t : ℝ) :
    Integrable (fun w => Real.exp (t * Y w)) μ := by
  rw [← mgf_pos_iff, centered_mgf h hy]
  exact Real.exp_pos _

/-- The exponential likelihood ratio has unit mass, including a zero score.
Local normalization for the Gaussian shift of van der Vaart (1998), Example 6.7. -/
theorem gaussian_tilt_probability (h : HasGaussianLaw Y μ) (hy : μ[Y] = 0) :
    IsProbabilityMeasure (μ.withDensity (fun w => ENNReal.ofReal
      (Real.exp (Y w - Var[Y;μ]/2)))) := by
  have hi : Integrable (fun w => Real.exp (Y w)) μ := by
    simpa only [one_mul] using centered_exp_integrable h hy 1
  have he : (∫ w, Real.exp (Y w) ∂μ) = Real.exp (Var[Y;μ]/2) := by
    simpa [mgf] using congrFun (centered_mgf h hy) 1
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [Real.exp_sub]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (ae_of_all _ (fun _ => div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)),
    integral_div, he, div_self (Real.exp_pos _).ne', ENNReal.ofReal_one]

private theorem centered_derivative (h : HasGaussianLaw Y μ) (hy : μ[Y] = 0) :
    Integrable (fun w => Y w * Real.exp (Y w)) μ ∧
    (∫ w, Y w * Real.exp (Y w) ∂μ) = Real.exp (Var[Y;μ]/2) * Var[Y;μ] := by
  have ht : 1 ∈ interior (integrableExpSet Y μ) := by
    have he : integrableExpSet Y μ = Set.univ :=
      Set.eq_univ_of_forall (centered_exp_integrable h hy)
    simp [he]
  refine ⟨by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1, ?_⟩
  have hd := hasDerivAt_mgf ht
  rw [centered_mgf h hy] at hd
  have he := ((((hasDerivAt_id' (1:ℝ)).pow 2).const_mul Var[Y;μ]).div_const 2).exp
  have eq := hd.unique he
  simp at eq
  rw [eq]

/-- Weighted first moment of a centered pair, local consequence
of the joint Gaussian premise in van der Vaart (1998), Example 6.7. -/
theorem gaussian_tilt_product
    (h : HasGaussianLaw (fun w => (Z w,Y w)) μ) (hz : μ[Z] = 0) (hy : μ[Y] = 0) :
    (∫ w, Z w * Real.exp (Y w - Var[Y;μ]/2) ∂μ) = cov[Z,Y;μ] := by
  by_cases hv : Var[Y;μ] = 0
  · have he : Y =ᵐ[μ] fun _ => 0 := by
      exact (ae_eq_integral_of_variance_eq_zero h.snd.memLp_two hv).mono fun _ hw =>
        hw.trans hy
    have hi : (∫ w, Z w * Real.exp (Y w - Var[Y;μ]/2) ∂μ) = ∫ w, Z w ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [he] with w hw
      simp [hw,hv]
    rw [hi,hz,covariance,hy]
    symm
    exact integral_eq_zero_of_ae (he.mono fun w hw => by simp [hw])
  let a := ScalarKalman.gain μ Z Y
  let R := fun w => Z w - a * Y w
  let W := fun w => Real.exp (Y w)
  have hR : Integrable R μ := h.fst.integrable.sub (h.snd.integrable.const_mul a)
  have hW : Integrable W μ := by
    simpa only [one_mul] using centered_exp_integrable h.snd hy 1
  have hI : IndepFun R W μ :=
    (ScalarKalman.residual_independent h hv).comp measurable_id Real.continuous_exp.measurable
  have hr : μ[R] = 0 := by
    unfold R
    rw [integral_sub h.fst.integrable (h.snd.integrable.const_mul a), integral_const_mul,hz,hy]
    ring
  have hrw : (∫ w, R w * W w ∂μ) = 0 := by
    rw [hI.integral_fun_mul_eq_mul_integral hR.aestronglyMeasurable hW.aestronglyMeasurable,hr,zero_mul]
  have he (w : Ω) : Z w * Real.exp (Y w - Var[Y;μ]/2) =
      (R w * W w + a * (Y w * Real.exp (Y w))) / Real.exp (Var[Y;μ]/2) := by
    rw [Real.exp_sub]
    unfold R W
    ring
  obtain ⟨hi,hd⟩ := centered_derivative h.snd hy
  have hi' : Integrable (fun w => R w * W w) μ := hI.integrable_mul hR hW
  simp_rw [he]
  rw [integral_div,integral_add hi' (hi.const_mul a),hrw,zero_add,integral_const_mul,hd,
    div_eq_iff (Real.exp_pos _).ne']
  unfold a ScalarKalman.gain
  field_simp

/-- Mean of the influence under the likelihood tilt, as needed for
`represents_of_regular_shift`. van der Vaart (1998), Example 6.7. -/
theorem gaussian_tilt_mean
    (h : HasGaussianLaw (fun w => (Z w,Y w)) μ) (hz : μ[Z] = 0) (hy : μ[Y] = 0) :
    (∫ w, Z w ∂μ.withDensity (fun v => ENNReal.ofReal
      (Real.exp (Y v - Var[Y;μ]/2)))) = cov[Z,Y;μ] := by
  have hm : AEMeasurable Y μ := h.snd.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm _ (Z _)]
  exact gaussian_tilt_product h hz hy

end Econometrics.Statistics
