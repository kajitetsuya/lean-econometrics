module

public import Econometrics.Statistics.Testing.NormalInterval
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics
noncomputable section

/-- Distribution function of a standard normal variate. -/
def normalCDF : ℝ → ℝ := cdf (gaussianReal 0 1)

theorem continuous_normalCDF : Continuous normalCDF := by
  let μ := gaussianReal 0 1
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal (by simp)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : ENNReal.ofReal (cdf μ x - Function.leftLim (cdf μ) x) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf, measure_singleton]
  exact (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    ((le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h))).trans ((cdf μ).rightLim_eq x).symm)

theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  let μ := gaussianReal 0 1
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal (by simp)
  have he : μ.map (fun z => -z) = μ := by simp [μ, gaussianReal_map_neg]
  have hp : (fun z : ℝ => -z) ⁻¹' Iic (-x) = Ici x := by ext; simp
  change cdf μ (-x) = 1 - cdf μ x
  rw [cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic,
    compl_Iic, measureReal_def, ← he, Measure.map_apply measurable_neg measurableSet_Iic, hp]
  rw [he]
  exact congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici.symm)

private theorem mass_oc {a b : ℝ} (h : a ≤ b) :
    (gaussianReal 0 1).real (Ioc a b) = normalCDF b - normalCDF a := by
  rw [measureReal_def, ← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf _).mono h))]
  rfl

theorem strictMono_normalCDF : StrictMono normalCDF := by
  intro x y h
  apply sub_pos.mp
  rw [← mass_oc h.le]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro he
  have hv := gaussianReal_absolutelyContinuous' 0 (by simp : (1 : NNReal) ≠ 0) he
  rw [Real.volume_Ioc] at hv
  exact (not_le.mpr (sub_pos.mpr h)) (ENNReal.ofReal_eq_zero.mp hv)


theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have h := normalCDF_neg 0
  rw [neg_zero] at h
  linarith

theorem normalCDF_lt_one (x : ℝ) : normalCDF x < 1 :=
  (strictMono_normalCDF (lt_add_one x)).trans_le (cdf_le_one _ _)

theorem normalCDF_Icc {a b : ℝ} (h : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) = normalCDF b - normalCDF a := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by simp)
  rw [measureReal_def, ← measure_congr Ioc_ae_eq_Icc]
  exact mass_oc h

private theorem inc (d : ℝ) : StrictMono (fun c => normalCDF (c+d) - normalCDF (-c)) :=
  fun _ _ h => sub_lt_sub (strictMono_normalCDF (add_lt_add_left h d))
    (strictMono_normalCDF (neg_lt_neg h))

theorem exists_imCutoff {α : ℝ} (ha : 0 < α ∧ α < 1) (d : ℝ) :
    ∃ c, normalCDF (c+d) - normalCDF (-c) = 1 - α := by
  have ht : Tendsto (fun c => normalCDF (c+d) - normalCDF (-c)) atTop (𝓝 1) := by
    have h : Tendsto normalCDF atTop (𝓝 1) := tendsto_cdf_atTop _
    have g : Tendsto normalCDF atBot (𝓝 0) := tendsto_cdf_atBot _
    simpa only [Function.comp_def, id_eq, sub_zero] using
      (h.comp (tendsto_atTop_add_const_right atTop d tendsto_id)).sub (g.comp tendsto_neg_atTop_atBot)
  obtain ⟨b, hb⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self 1 ha.1))).exists
  refine intermediate_value_univ (-d/2) b (f := fun c => normalCDF (c+d) - normalCDF (-c))
    ((continuous_normalCDF.comp (continuous_id.add continuous_const)).sub
      (continuous_normalCDF.comp continuous_neg)) ?_
  exact ⟨by rw [show -d/2+d = -(-d/2) by ring,
    sub_self]; exact sub_nonneg.mpr ha.2.le, hb.le⟩

/-- Imbens–Manski cutoff for signed normalized width. α is noncoverage. -/
def imCutoff (α d : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then (exists_imCutoff h d).choose else 0

variable {α : ℝ}

theorem imCutoff_spec (ha : 0 < α ∧ α < 1) (d : ℝ) :
    normalCDF (imCutoff α d + d) - normalCDF (-imCutoff α d) = 1 - α := by
  rw [imCutoff, dite_eq_left ha]
  exact (exists_imCutoff ha d).choose_spec

theorem imCutoff_unique (ha : 0 < α ∧ α < 1) {d c : ℝ}
    (h : normalCDF (c+d) - normalCDF (-c) = 1 - α) : c = imCutoff α d :=
  (inc d).injective (h.trans (imCutoff_spec ha d).symm)

theorem imCutoff_zero (ha : 0 < α ∧ α < 1) : imCutoff α 0 = normalCutoff α := by
  symm
  apply imCutoff_unique ha
  rw [add_zero, ← normalCDF_Icc (neg_le_self (normalCutoff_pos ha.1 ha.2).le)]
  exact gaussianReal_normalCutoff ha.1 ha.2

theorem strictAnti_imCutoff (ha : 0 < α ∧ α < 1) : StrictAnti (imCutoff α) := by
  intro x y h
  apply (inc y).lt_iff_lt.mp
  simp only [imCutoff_spec ha]
  rw [← imCutoff_spec ha x]
  have H := strictMono_normalCDF (add_lt_add_right h (imCutoff α x))
  linarith


theorem continuous_imCutoff (α : ℝ) : Continuous (imCutoff α) := by
  by_cases ha : 0 < α ∧ α < 1
  · refine continuous_iff_continuousAt.mpr fun d => tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      have ht : Continuous (fun x => normalCDF (b+x) - normalCDF (-b)) :=
        (continuous_normalCDF.comp (continuous_const.add continuous_id)).sub continuous_const
      have hlt := inc d hb
      simp only [imCutoff_spec ha] at hlt
      filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hlt)] with x hx
      exact (inc x).lt_iff_lt.mp (by simpa only [imCutoff_spec ha] using hx)
    · intro b hb
      have ht : Continuous (fun x => normalCDF (b+x) - normalCDF (-b)) :=
        (continuous_normalCDF.comp (continuous_const.add continuous_id)).sub continuous_const
      have hlt := inc d hb
      simp only [imCutoff_spec ha] at hlt
      filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hlt)] with x hx
      exact (inc x).lt_iff_lt.mp (by simpa only [imCutoff_spec ha] using hx)
  · simp only [funext (show ∀ d, imCutoff α d = 0 from fun d => by simp [imCutoff, ha])]
    exact continuous_const

theorem normalCDF_normalCutoff_double (ha : 0 < α ∧ α ≤ 1/2) :
    normalCDF (normalCutoff (2*α)) = 1 - α := by
  rcases ha.2.eq_or_lt with h | h
  · rw [h, show (2:ℝ)*(1/2) = 1 by norm_num]
    simp [normalCutoff, normalCDF_zero]
    norm_num
  have h' : 0 < 2*α ∧ 2*α < 1 := by constructor <;> linarith [ha.1]
  have he := imCutoff_spec h' 0
  rw [imCutoff_zero h', add_zero, normalCDF_neg] at he
  linarith

theorem oneSided_lt_imCutoff (ha : 0 < α ∧ α ≤ 1/2) (d : ℝ) :
    normalCutoff (2*α) < imCutoff α d := by
  apply strictMono_normalCDF.lt_iff_lt.mp
  rw [normalCDF_normalCutoff_double ha]
  have he := imCutoff_spec ⟨ha.1, by linarith [ha.2]⟩ d
  rw [normalCDF_neg] at he
  linarith [normalCDF_lt_one (imCutoff α d + d)]

theorem tendsto_imCutoff (ha : 0 < α ∧ α ≤ 1/2) :
    Tendsto (imCutoff α) atTop (𝓝 (normalCutoff (2*α))) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun d =>
    hb.trans (oneSided_lt_imCutoff ha d), ?_⟩
  intro b hb
  have ht : Tendsto normalCDF atTop (𝓝 1) := tendsto_cdf_atTop _
  have hh := strictMono_normalCDF hb
  rw [normalCDF_normalCutoff_double ha] at hh
  have hv : 1 - α + normalCDF (-b) < 1 := by rw [normalCDF_neg]; linarith
  filter_upwards [(ht.comp (tendsto_atTop_add_const_left atTop b tendsto_id)).eventually
    (lt_mem_nhds hv)] with x hx
  apply (inc x).lt_iff_lt.mp
  simp only [imCutoff_spec (show 0 < α ∧ α < 1 from ⟨ha.1, by linarith [ha.2]⟩)]
  exact lt_sub_iff_add_lt.mpr hx


theorem imCutoff_pos (ha : 0 < α ∧ α ≤ 1/2) (d : ℝ) : 0 < imCutoff α d := by
  apply lt_of_le_of_lt _ (oneSided_lt_imCutoff ha d)
  apply strictMono_normalCDF.le_iff_le.mp
  rw [normalCDF_zero, normalCDF_normalCutoff_double ha]
  linarith [ha.2]

private theorem shift_mass (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    normalCDF (c+x) - normalCDF c = ∫ z in (0:ℝ)..x, gaussianPDFReal 0 1 (c+z) := by
  rw [intervalIntegral.integral_comp_add_left, add_zero,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hx),
    ← mass_oc (le_add_of_nonneg_right hx), measureReal_def,
    gaussianReal_apply_eq_integral _ (by simp), ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- Moving a given amount of slack from one endpoint to the other can only
increase coverage compared with assigning all slack to one side. -/
theorem normalCDF_split {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    normalCDF c + normalCDF (c + (x+y)) ≤ normalCDF (c+x) + normalCDF (c+y) := by
  have h : normalCDF (c+y+x) - normalCDF (c+y) ≤ normalCDF (c+x) - normalCDF c := by
    rw [shift_mass _ hx, shift_mass _ hx]
    refine intervalIntegral.integral_mono_on hx
      ((integrable_gaussianPDFReal _ _).comp_add_left _).intervalIntegrable
      ((integrable_gaussianPDFReal _ _).comp_add_left _).intervalIntegrable ?_
    intro z hz
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hz' := hz.1
    exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (by positivity)
      (by linarith : c+z ≤ c+y+z) 2)) (by norm_num)
  rw [show c+(x+y) = c+y+x by ring]
  linarith

/-- With a common standard normal error, x and y are the distances to
the endpoints in standard-error units. Both endpoints attain the bound. -/
theorem im_gaussian_coverage (ha : 0 < α ∧ α ≤ 1/2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let c := imCutoff α (x+y)
    let p := (gaussianReal 0 1).real (Icc (-(c+y)) (c+x))
    1 - α ≤ p ∧ (x = 0 ∨ y = 0 → p = 1 - α) := by
  intro c p
  have hc : 0 < c := imCutoff_pos ha _
  have he : normalCDF (c + (x+y)) - normalCDF (-c) = 1 - α :=
    imCutoff_spec ⟨ha.1, by linarith [ha.2]⟩ _
  rw [normalCDF_neg] at he
  have hp : p = normalCDF (c+x) - (1 - normalCDF (c+y)) := by
    unfold p
    rw [normalCDF_Icc (by linarith : -(c+y) ≤ c+x), normalCDF_neg]
  rw [hp]
  constructor
  · linarith [normalCDF_split hc.le hx hy]
  · rintro (h|h) <;> rw [h] at he ⊢ <;> simp only [zero_add, add_zero] at he ⊢ <;> linarith

end
end Econometrics.Statistics

