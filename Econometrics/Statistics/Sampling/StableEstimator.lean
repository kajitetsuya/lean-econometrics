module

public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Shrinking central intervals under nonstandard normalizations

Local derivations. The first lemma detects the atom at zero by averaging
the characteristic function over growing intervals. The second applies to
any limit without an atom at zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics

variable {Q : Measure ℝ} [IsProbabilityMeasure Q]

private theorem sinc_limit (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => Real.sinc ((n:ℝ)*x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*|x|) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_pos (abs_pos.mpr hx) tendsto_const_nhds
  apply squeeze_zero_norm' _ ht.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs, Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx),
    abs_div,abs_mul, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private theorem sinc_integral (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    Tendsto (fun n : ℕ => ∫ x, Real.sinc ((n:ℝ) * x) ∂Q) atTop (𝓝 (Q.real {0})) := by
  have he : (∫ x : ℝ, ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) x ∂Q) = Q.real {0} := by
    rw [integral_indicator (measurableSet_singleton _),setIntegral_const,smul_eq_mul,mul_one]
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact Real.abs_sinc_le_one _
  · by_cases hx : x = 0
    · subst x
      simp
    · simpa [hx] using sinc_limit x hx

/-- Decay of the characteristic function on each nonzero ray excludes
an atom at zero. By Mathlib's integral_charFun_Icc. -/
theorem measure_zero_singleton_of_charFun_decay
    (h : ∀ t : ℝ, t ≠ 0 → Tendsto (fun n : ℕ => charFun Q ((n:ℝ)*t)) atTop (𝓝 0)) :
    Q {0} = 0 := by
  let I := Ioc (-1:ℝ) 1
  have : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
  have ht : Tendsto (fun n : ℕ => ∫ t in I, charFun Q ((n:ℝ)*t)) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict I) (G := ℂ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (measurable_charFun.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun _ => ae_of_all _ fun _ => norm_charFun_le_one _) ?_
    have hne : ∀ᵐ t ∂volume.restrict I, t ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with t ht
    exact h t ht
  have hl : Tendsto (fun n : ℕ => ∫ t in I, charFun Q ((n:ℝ)*t)) atTop
      (𝓝 (2 * (Q.real {0} : ℂ))) := by
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (sinc_integral Q)).const_mul 2).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 2 * (↑(∫ x, Real.sinc ((n:ℝ)*x) ∂Q) : ℂ) = ∫ t in Ioc (-1:ℝ) 1, charFun Q ((n:ℝ)*t)
    have hp : 0 < (n:ℝ) := by positivity
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_left (charFun Q) hp.ne',mul_neg_one,mul_one,
      integral_charFun_Icc hp,Complex.real_smul]
    push_cast
    have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have he := tendsto_nhds_unique hl ht
  simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using he

/-- Shrinking absolute cutoffs capture asymptotically zero probability
when the limit has no atom at zero. Local comparison. -/
theorem shrinking_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h : TendstoInDistribution X atTop id (fun _ => P) Q)
    (hq : Q {0} = 0) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | |X n ω| ≤ r n}) atTop (𝓝 0) := by
  have ht : TendstoInMeasure P (fun n _ => r n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hr)
  have hl := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => |z.1| - z.2) (by fun_prop) ht (fun _ => aemeasurable_const)
  have hb : Q.map (fun z => |id z| - 0) (frontier (Iic (0:ℝ))) = 0 := by
    rw [frontier_Iic, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    rw [show (fun z : ℝ => |id z| - 0) ⁻¹' ({0} : Set ℝ) = {0} by ext; simp]
    exact hq
  have hu := tendsto_measureReal_acceptance hl measurableSet_Iic hb
  simpa [sub_nonpos,measureReal_def,hq] using hu

end Econometrics.Statistics
