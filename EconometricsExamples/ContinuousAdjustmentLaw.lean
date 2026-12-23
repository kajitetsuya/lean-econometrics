module
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! # Selection on a continuous covariate in a product of two uniform laws -/
@[expose] public section

open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace Econometrics.Examples.ContinuousAdjustment

def uniform : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

def μ : Measure (ℝ × ℝ) := uniform.prod uniform
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def X (ω : ℝ × ℝ) := ω.1
def U (ω : ℝ × ℝ) := ω.2

theorem X_meas : Measurable X := measurable_fst
theorem U_meas : Measurable U := measurable_snd
theorem X_law : μ.map X = uniform := Measure.fst_prod
theorem U_law : μ.map U = uniform := Measure.snd_prod
theorem independent : IndepFun X U μ :=
  indepFun_prod (μ := uniform) (ν := uniform) measurable_id measurable_id

theorem support : ∀ᵐ x ∂uniform, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem X_support : ∀ᵐ ω ∂μ, X ω ∈ Icc (0 : ℝ) 1 :=
  ae_of_ae_map X_meas.aemeasurable (by rw [X_law]; exact support)

theorem uniform_cdf {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uniform.real (Iic x) = x := by
  have he : Iic x ∩ Icc 0 1 = Icc 0 x := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hx.2⟩⟩
  rw [uniform, measureReal_restrict_apply measurableSet_Iic, he, Real.volume_real_Icc_of_le hx.1,
    sub_zero]

theorem uniform_mean : (∫ x, x ∂uniform) = 1/2 := by
  rw [uniform, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

def p (x : ℝ) := 1/4 + x/2
def A (ω : ℝ × ℝ) : Bool := if U ω ≤ p (X ω) then true else false
def e (a : Bool) (x : ℝ) := if a then p x else 1 - p x
def response (a : Bool) (x : ℝ) := if a then 1 + 2*x else x
def V (a : Bool) := response a ∘ X
def Y (ω : ℝ × ℝ) := V (A ω) ω

theorem p_meas : Measurable p := by unfold p; fun_prop
theorem A_meas : Measurable A :=
  Measurable.ite (measurableSet_le U_meas (p_meas.comp X_meas)) measurable_const measurable_const
theorem e_meas (a : Bool) : Measurable (e a) := by
  cases a
  · exact measurable_const.sub p_meas
  · exact p_meas
theorem response_meas (a : Bool) : Measurable (response a) := by
  cases a
  · exact measurable_id
  · exact measurable_const.add (measurable_const.mul measurable_id)
theorem V_meas (a : Bool) : Measurable (V a) := (response_meas a).comp X_meas

theorem Y_meas : Measurable Y := by
  have h : Y = fun ω => if A ω = true then V true ω else V false ω := by
    funext ω
    unfold Y
    cases A ω <;> simp
  rw [h]
  exact Measurable.ite (A_meas (measurableSet_singleton true)) (V_meas true) (V_meas false)

theorem e_bound (a : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    e a x ∈ Icc (1/4 : ℝ) (3/4) := by
  cases a <;> simp [e, p] <;> constructor <;> linarith [hx.1, hx.2]

theorem overlap (a : Bool) : ∀ᵐ x ∂μ.map X, 1/4 ≤ e a x := by
  rw [X_law]
  exact support.mono fun x hx => (e_bound a hx).1

theorem e_int (a : Bool) : Integrable (e a) (μ.map X) := by
  rw [X_law]
  exact Integrable.of_mem_Icc _ _ (e_meas a).aemeasurable (support.mono fun _ hx => e_bound a hx)

theorem response_bound (a : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    response a x ∈ Icc (0 : ℝ) 3 := by
  cases a <;> simp [response] <;> constructor <;> linarith [hx.1, hx.2]

theorem response_int (a : Bool) : Integrable (response a) (μ.map X) := by
  rw [X_law]
  exact Integrable.of_mem_Icc _ _ (response_meas a).aemeasurable
    (support.mono fun _ hx => response_bound a hx)

theorem V_int (a : Bool) : Integrable (V a) μ := (response_int a).comp_measurable X_meas
theorem Y_int : Integrable Y μ :=
  Integrable.of_mem_Icc 0 3 Y_meas.aemeasurable
    (X_support.mono fun ω hx => response_bound (A ω) hx)

theorem mean_control : (∫ ω, V false ω ∂μ) = 1/2 := by
  simp only [V, Function.comp_apply]
  rw [← integral_map X_meas.aemeasurable (response_meas false).aestronglyMeasurable, X_law]
  exact uniform_mean

theorem mean_treated : (∫ ω, V true ω ∂μ) = 2 := by
  simp only [V, Function.comp_apply]
  rw [← integral_map X_meas.aemeasurable (response_meas true).aestronglyMeasurable, X_law]
  have hi : Integrable (fun x : ℝ => x) uniform :=
    Integrable.of_mem_Icc _ _ measurable_id.aemeasurable support
  change (∫ x, (1:ℝ) + 2*x ∂uniform) = _
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, uniform_mean]
  norm_num

theorem ate : (∫ ω, V true ω ∂μ) - (∫ ω, V false ω ∂μ) = 3/2 := by
  rw [mean_control, mean_treated]
  norm_num

def arm (a : Bool) (ω : ℝ × ℝ) : ℝ := if A ω = a then 1 else 0

theorem arm_int (a : Bool) : Integrable (arm a) μ := by
  have he : arm a = (A ⁻¹' {a}).indicator (fun _ => (1:ℝ)) := by
    ext ω
    simp [arm, Set.indicator]
  rw [he]
  exact (integrable_const _).indicator (A_meas (measurableSet_singleton _))

theorem section_mean (a : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ u, arm a (x,u) ∂uniform) = e a x := by
  have he : (fun u => arm true (x,u)) = (Iic (p x)).indicator (1 : ℝ → ℝ) := by
    ext u
    by_cases h : u ≤ p x <;> simp [arm, A, X, U, Set.indicator, h]
  have hb := e_bound true hx
  have hp : p x ∈ Icc (0 : ℝ) 1 := by
    change p x ∈ Icc (1/4 : ℝ) (3/4) at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  cases a
  · have hf : (fun u => arm false (x,u)) =
        fun u => 1 - (Iic (p x)).indicator (1 : ℝ → ℝ) u := by
      ext u
      by_cases h : u ≤ p x <;> simp [arm, A, X, U, Set.indicator, h]
    have hi : Integrable ((Iic (p x)).indicator (1 : ℝ → ℝ)) uniform :=
      (integrable_const 1).indicator measurableSet_Iic
    rw [hf, integral_sub (integrable_const _) hi, integral_indicator_one measurableSet_Iic,
      uniform_cdf hp]
    simp [e]
  · rw [he, integral_indicator_one measurableSet_Iic, uniform_cdf hp]
    rfl

theorem propensity_identity (a : Bool) (s : Set ℝ) :
    (∫ x in s, e a x ∂μ.map X) = ∫ ω in X ⁻¹' s, arm a ω ∂μ := by
  have he : X ⁻¹' s = s ×ˢ univ := by ext ω; simp [X]
  have hi : IntegrableOn (arm a) (s ×ˢ univ) (uniform.prod uniform) := (arm_int a).integrableOn
  rw [X_law, he, μ, setIntegral_prod _ hi]
  simp only [setIntegral_univ]
  exact integral_congr_ae ((ae_restrict_of_ae support).mono fun _ hx => (section_mean a hx).symm)

end Econometrics.Examples.ContinuousAdjustment
