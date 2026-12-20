module

public import Econometrics.Statistics.Sampling.ExponentLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! # A symmetric power expansion at the origin -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Econometrics.Statistics

/-- Small-frequency expansion of one observation yields both the
existence of the target law and convergence to it. The scale parameter c is
positive to exclude a point mass. No second moment is used. -/
theorem symmetric_power_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (α c : ℝ) (ha : 0 < α) (_hc : 0 < c)
    (h : Tendsto (fun t : ℝ => (charFun (P.map (X 0)) t - 1) / (↑(|t| ^ α) : ℂ))
      (𝓝[≠] 0) (𝓝 (-(c : ℂ)))) :
    ∃ Q : ProbabilityMeasure ℝ,
      (∀ t : ℝ, charFun (Q : Measure ℝ) t = Complex.exp (-(c : ℂ) * ↑(|t| ^ α))) ∧
      TendstoInDistribution (fun (n : ℕ) ω => ((n : ℝ) ^ (1/α : ℝ))⁻¹ *
        ∑ k ∈ Finset.range n, X k ω) atTop id (fun _ => P) (Q : Measure ℝ) := by
  let a := fun n : ℕ => ((n : ℝ) ^ (1/α : ℝ))⁻¹
  let ψ := fun t : ℝ => -(c : ℂ) * ↑(|t| ^ α)
  have hc : ContinuousAt (fun t => Complex.exp (ψ t)) 0 := by
    have hpow : Continuous (fun t : ℝ => |t| ^ α) :=
      continuous_abs.rpow_const fun _ => Or.inr ha.le
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hpow))).continuousAt
  have hh (t : ℝ) : Tendsto (fun n : ℕ => (n:ℂ) *
      (charFun (P.map (X 0)) (a n * t) - 1)) atTop (𝓝 (ψ t)) := by
    by_cases hz : t = 0
    · have hp := (hd 0).aemeasurable_fst
      have : IsProbabilityMeasure (P.map (X 0)) := (Measure.isProbabilityMeasure_map_iff hp).mpr inferInstance
      subst t
      simp only [mul_zero,charFun_zero,probReal_univ,Complex.ofReal_one,sub_self,
        ψ,abs_zero,Real.zero_rpow ha.ne',Complex.ofReal_zero]
      exact tendsto_const_nhds
    have hp (n : ℕ) (hn : 0 < n) : 0 < a n :=
      inv_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    have hs : Tendsto a atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (one_div_pos.mpr ha)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have ht : Tendsto (fun n => a n * t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs.mul_const t, ?_⟩
      exact (eventually_gt_atTop 0).mono fun n hn => mul_ne_zero (hp n hn).ne' hz
    refine ((h.comp ht).mul_const (↑(|t| ^ α) : ℂ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have he : a n ^ α = (n : ℝ)⁻¹ := by
      unfold a
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hn'.le, one_div,
        inv_mul_cancel₀ ha.ne', Real.rpow_one]
    have ht' : (↑(|t| ^ α) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hz) _).ne'
    simp only [Function.comp_apply,abs_mul,abs_of_pos (hp n hn),
      Real.mul_rpow (hp n hn).le (abs_nonneg _),he,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast]
    field_simp
  have hh' := iid_exponent_limit hi hd a (fun _ => 0) ψ hc
    (by simp only [sub_zero]; exact hh)
  simpa only [sub_zero] using hh'

end Econometrics.Statistics
