module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Econometrics.Statistics.PowerTails
noncomputable section

/-! Local calculation for symmetric exact power tails on |x|>1.
Each radial density is normalized separately before symmetrization.
The coefficient is retained as a convergent integral. -/

/-- Density of the magnitude on the ray (1,∞). -/
def radial (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 1)).withDensity (fun x : ℝ => ENNReal.ofReal (α * x ^ (-1-α)))

/-- Equal mixture of a Pareto magnitude and its reflection. -/
def symmetricPareto (α : ℝ) : Measure ℝ :=
  (1/2 : ℝ≥0∞) • (radial α + (radial α).map (fun x => -x))

/-- Integrand for the real part of the characteristic exponent. -/
def loss (α x : ℝ) := (1 - Real.cos x) * |x| ^ (-1-α)

def coefficient (α : ℝ) := α * ∫ x in Ioi 0, loss α x

variable {α : ℝ}

theorem radial_probability (ha : 0 < α) : IsProbabilityMeasure (radial α) := by
  have hh : -1-α < -1 := by linarith
  have hf := (integrableOn_Ioi_rpow_of_lt hh zero_lt_one).const_mul α
  constructor
  rw [radial,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf,integral_const_mul,integral_Ioi_rpow_of_lt hh zero_lt_one]
  · rw [Real.one_rpow,show -1-α+1 = -α by ring,neg_div_neg_eq,
      mul_one_div,div_self ha.ne',ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    exact mul_nonneg ha.le (Real.rpow_nonneg hx'.le _)

theorem probability (ha : 0 < α) : IsProbabilityMeasure (symmetricPareto α) := by
  have := radial_probability ha
  have h : IsProbabilityMeasure ((radial α).map (fun x => -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  constructor
  rw [symmetricPareto,Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ,
    measure_univ,one_add_one_eq_two,ENNReal.div_mul_cancel (by norm_num) (by simp)]

private theorem nonneg (α : ℝ) : 0 ≤ loss α :=
  fun x => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg (abs_nonneg x) _)

/-- Near zero the oscillation factor dominates by x², whereas in the
upper tail it is bounded by two. -/
theorem integrable_loss (ha : 0 < α) (hb : α < 2) :
    IntegrableOn (loss α) (Ioi 0) := by
  have hm : Measurable (loss α) := by unfold loss; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (show -1 < 1-α by linarith)
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hp : 0 < x := hx.1
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg α x)]
    change (1-Real.cos x) * |x| ^ (-1-α) ≤ x ^ (1-α)
    rw [abs_of_pos hp,show 1-α = 2+(-1-α) by ring,Real.rpow_add hp,Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.one_sub_sq_div_two_le_cos (x := x), sq_nonneg x]) (Real.rpow_nonneg hp.le _)
  · have hi := (integrableOn_Ioi_rpow_of_lt (show -1-α < -1 by linarith) zero_lt_one).const_mul 2
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg α x)]
    change (1-Real.cos x) * |x| ^ (-1-α) ≤ 2 * x ^ (-1-α)
    rw [abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos x])
      (Real.rpow_nonneg hp.le _)

theorem coefficient_pos (ha : 0 < α) (hb : α < 2) : 0 < coefficient α := by
  apply mul_pos ha
  rw [integral_pos_iff_support_of_nonneg (nonneg α) (integrable_loss ha hb)]
  apply lt_of_lt_of_le (b := (volume.restrict (Ioi 0)) (Ioo 0 Real.pi))
  · rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  apply measure_mono
  intro x hx
  have hp : 0 < x := hx.1
  have hc : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hp.le,hx.2.le⟩ hp
  exact (mul_pos (sub_pos.mpr hc) (Real.rpow_pos_of_pos (abs_pos.mpr hp.ne') _)).ne'


theorem charFun_symmetric (ha : 0 < α) (t : ℝ) :
    charFun (symmetricPareto α) t = ↑(∫ x, Real.cos (t*x) ∂radial α) := by
  have := radial_probability ha
  have : IsProbabilityMeasure ((radial α).map (fun x => -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let f := fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)
  have mf : Measurable f := by unfold f; fun_prop
  have int (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ := by
    refine Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    simp [f,Complex.norm_exp]
  have hn : Integrable (fun x => f (-x)) (radial α) :=
    (int ((radial α).map (fun x => -x))).comp_measurable measurable_neg
  have he (x : ℝ) : f x + f (-x) = (2 : ℂ) * ↑(Real.cos (t*x)) := by
    unfold f
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,mul_neg,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_mul]
    ring
  rw [charFun_apply_real,symmetricPareto,integral_smul_measure]
  change (1/2 : ℝ≥0∞).toReal • (∫ x, f x ∂(radial α + (radial α).map (fun x => -x))) = _
  rw [integral_add_measure (int _) (int _),integral_map measurable_neg.aemeasurable
    mf.aestronglyMeasurable,← integral_add (int _) hn]
  simp_rw [he]
  rw [integral_const_mul,integral_complex_ofReal,Complex.real_smul]
  norm_num
  ring

private theorem scaled (ha : 0 < α) {u : ℝ} (hu : 0 < u) :
    (∫ x, (1-Real.cos (u*x)) ∂radial α) =
      α * u^α * ∫ x in Ioi u, loss α x := by
  have hs := integral_comp_mul_left_Ioi' (loss α) 1 hu
  rw [mul_one,smul_eq_mul] at hs
  rw [← hs, radial,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← mul_assoc,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hp : 0 < x := zero_lt_one.trans hx
  have hv : u^α * u * u^(-1-α) = 1 := by
    rw [← Real.rpow_add_one hu.ne', ← Real.rpow_add hu, show α+1+(-1-α)=0 by ring,
      Real.rpow_zero]
  rw [smul_eq_mul,ENNReal.toReal_ofReal (mul_nonneg ha.le (Real.rpow_nonneg hp.le _)),
    loss, abs_of_pos (mul_pos hu hp),Real.mul_rpow hu.le hp.le]
  linear_combination -(α * x^(-1-α) * (1-Real.cos (u*x))) * hv

private theorem limit_integral (ha : 0 < α) (hb : α < 2) :
    Tendsto (fun t : ℝ => ∫ x in Ioi |t|, loss α x) (𝓝 0)
      (𝓝 (∫ x in Ioi 0, loss α x)) := by
  have hi := integrable_loss ha hb
  let F := fun t : ℝ => (Ioi |t|).indicator (loss α)
  have hd : Tendsto (fun t => ∫ x in Ioi 0, F t x) (𝓝 0)
      (𝓝 (∫ x in Ioi 0, loss α x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (loss α)
      (.of_forall fun t => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
      (.of_forall fun t => ae_of_all _ fun x => ?_) hi ?_
    · by_cases h : x ∈ Ioi |t|
      · rw [show F t x = loss α x from indicator_of_mem h _,Real.norm_eq_abs,
          abs_of_nonneg (nonneg α x)]
      · rw [show F t x = 0 from indicator_of_notMem h _,norm_zero]
        exact nonneg α x
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      apply tendsto_const_nhds.congr'
      have ht : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0:ℝ))
      filter_upwards [ht.eventually (gt_mem_nhds (mem_Ioi.mp hx))] with t h
      exact (indicator_of_mem (mem_Ioi.mpr h) (loss α)).symm
  refine hd.congr' (.of_forall fun t => ?_)
  rw [show F t = (Ioi |t|).indicator (loss α) from rfl,setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (abs_nonneg t))]

/-- The exact Pareto domain-of-attraction calculation with the normalization
n^(1/α). The punctured limit includes both signs of frequency. -/
theorem expansion (ha : 0 < α) (hb : α < 2) :
    Tendsto (fun t : ℝ => (charFun (symmetricPareto α) t - 1) / (↑(|t| ^ α) : ℂ))
      (𝓝[≠] 0) (𝓝 (-(coefficient α : ℂ))) := by
  have hi := (limit_integral ha hb).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hi.const_mul α)).neg
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < |t| := abs_pos.mpr ht'
  have := radial_probability ha
  have hc : Integrable (fun x => Real.cos (t*x)) (radial α) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have he (x : ℝ) : Real.cos (|t| * x) = Real.cos (t*x) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_mul,Real.cos_neg]
  have h := scaled ha hp
  simp_rw [he] at h
  rw [integral_sub (integrable_const _) hc,integral_const,probReal_univ,one_smul] at h
  have hn : (↑(|t| ^ α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp α).ne'
  simp only [Function.comp_apply]
  rw [charFun_symmetric ha,eq_div_iff hn]
  have hc' := congrArg Complex.ofReal h
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul] at hc'
  push_cast
  linear_combination hc'

end
end Econometrics.Statistics.PowerTails

