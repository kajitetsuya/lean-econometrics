module

public import Econometrics.Statistics.Sampling.ExponentLimit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Skew characteristic exponents and centering

Local derivations for the positive-sign characteristic function.
The input is a small-frequency expansion of one observation. The existence
of an observation law satisfying it is an assumption, so no arbitrary
coefficient is asserted to specify a characteristic function.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

namespace Econometrics.Statistics.SkewLimit

/-- Homogeneous exponent. The difference of powers is sign(t) |t|^α.
The coefficient κ absorbs any trigonometric convention for skewness. -/
def power (α σ κ t : ℝ) : ℂ :=
  ↑(-σ * |t| ^ α) + ↑(κ * ((max t 0) ^ α - (max (-t) 0) ^ α)) * Complex.I

/-- Index-one exponent with a negative logarithmic phase. -/
def logarithmic (σ κ δ t : ℝ) : ℂ :=
  ↑(-σ * |t|) + ↑(δ*t - κ * (t * Real.log t)) * Complex.I

private theorem exp_limit (z : ℂ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (Complex.exp (z / n) - 1)) atTop (𝓝 z) := by
  have hd : HasDerivAt (fun u : ℂ => Complex.exp (z*u)) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul z).cexp
  have ht : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [Function.comp_def,zero_add,mul_zero,Complex.exp_zero,inv_inv,
    smul_eq_mul,div_eq_mul_inv] using hd.tendsto_slope_zero.comp ht

private theorem transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : ℝ) (a b : ℕ → ℝ) (f ψ : ℝ → ℂ)
    (hex : Tendsto (fun u => ‖charFun μ u - Complex.exp (f u)‖ / |u| ^ α) (𝓝 0) (𝓝 0))
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ n > 0, 0 < a n)
    (hscale : ∀ n > 0, (a n)^α = (n:ℝ)⁻¹)
    (hψ : ψ 0 = 0)
    (hphase : ∀ n > 0, ∀ t : ℝ,
      f (a n*t) + ↑((a n*t)*(-b n)) * Complex.I = ψ t / n)
    (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (charFun μ (a n*t) *
      Complex.exp (↑((a n*t)*(-b n)) * Complex.I) - 1)) atTop (𝓝 (ψ t)) := by
  by_cases hz : t = 0
  · subst t
    simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,charFun_zero,
      probReal_univ,Complex.ofReal_one,mul_one,sub_self,hψ]
    exact tendsto_const_nhds
  have ht := ha.mul_const t
  rw [zero_mul] at ht
  have he := (hex.comp ht).mul_const (|t| ^ α)
  rw [zero_mul] at he
  have hr : Tendsto (fun n : ℕ => (n:ℂ) * (charFun μ (a n*t) - Complex.exp (f (a n*t))) *
      Complex.exp (↑((a n*t)*(-b n)) * Complex.I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hv := Real.rpow_pos_of_pos (abs_pos.mpr hz) α
    simp only [Function.comp_apply,norm_mul,Complex.norm_natCast,
      Complex.norm_exp_ofReal_mul_I,mul_one,abs_mul,abs_of_pos (hp n hn),
      Real.mul_rpow (hp n hn).le (abs_nonneg t),hscale n hn]
    field_simp
  have hh := hr.add (exp_limit (ψ t))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← hphase n hn t, Complex.exp_add]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

private theorem shifted (μ : Measure ℝ) (b t : ℝ) :
    charFun (μ.map (fun x => x - b)) t =
      charFun μ t * Complex.exp (↑(t * (-b)) * Complex.I) := by
  simp only [sub_eq_add_neg, charFun_map_add_const, Real.inner_apply, mul_comm (-b) t]

/-- Exact logarithmic correction for both positive and negative
frequencies. Real.log on the real line means log of the absolute value. -/
theorem log_phase (σ κ δ t : ℝ) {n : ℕ} (hn : 0 < n) :
    logarithmic σ κ δ ((n:ℝ)⁻¹*t) +
      ↑(((n:ℝ)⁻¹*t)*(-(κ*Real.log n))) * Complex.I = logarithmic σ κ δ t / n := by
  by_cases ht : t = 0
  · simp [ht,logarithmic]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold logarithmic
  rw [Real.log_mul (inv_pos.mpr hp).ne' ht,Real.log_inv,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  push_cast
  field_simp
  ring

private theorem power_scale {α a : ℝ} (ha : 0 < a) (σ κ t : ℝ) :
    power α σ κ (a*t) = ↑(a^α) * power α σ κ t := by
  have hm (u : ℝ) : max (a*u) 0 = a*max u 0 := by
    rcases le_total 0 u with h|h
    · rw [max_eq_left h,max_eq_left (mul_nonneg ha.le h)]
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.le h),mul_zero]
  unfold power
  rw [abs_mul,abs_of_pos ha,← mul_neg,hm,hm,Real.mul_rpow ha.le (abs_nonneg t),
    Real.mul_rpow ha.le (le_max_right _ _),Real.mul_rpow ha.le (le_max_right _ _)]
  push_cast
  ring

/-- The expansion is for one observation centered at c.
Use c = 0 for an uncentered expansion, or a known finite mean when the
expansion holds after subtracting it. The consequence only needs α > 0.
At α = 1 this homogeneous form has a linear phase and covers no log term. -/
theorem power_limit (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    {α : ℝ} (hα : 0 < α) (σ κ c : ℝ)
    (hex : Tendsto (fun u => ‖charFun (P.map (fun ω => X 0 ω - c)) u -
      Complex.exp (power α σ κ u)‖ / |u| ^ α) (𝓝 0) (𝓝 0)) :
    ∃ Q : ProbabilityMeasure ℝ,
      (∀ t, charFun (Q : Measure ℝ) t = Complex.exp (power α σ κ t)) ∧
      TendstoInDistribution (fun (n : ℕ) ω => ((n:ℝ) ^ (1/α : ℝ))⁻¹ *
        ∑ k ∈ Finset.range n, (X k ω - c)) atTop id (fun _ => P) (Q : Measure ℝ) := by
  let a := fun n : ℕ => ((n:ℝ) ^ (1/α : ℝ))⁻¹
  have ha : Tendsto a atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (one_div_pos.mpr hα)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hp (n : ℕ) (hn : 0 < n) : 0 < a n :=
    inv_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hs (n : ℕ) (_ : 0 < n) : (a n)^α = (n:ℝ)⁻¹ := by
    unfold a
    rw [Real.inv_rpow (by positivity),← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hα.ne', Real.rpow_one]
  have hz : power α σ κ 0 = 0 := by simp [power,Real.zero_rpow hα.ne']
  have hc : Continuous (power α σ κ) := by
    unfold power
    fun_prop (disch := exact Or.inr hα.le)
  refine iid_exponent_limit hi hd a (fun _ => c) (power α σ κ)
    (Complex.continuous_exp.comp hc).continuousAt ?_
  intro t
  have hm := (hd 0).aemeasurable_fst.sub_const c
  let : IsProbabilityMeasure (P.map (fun ω => X 0 ω - c)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hphase (n : ℕ) (hn : 0 < n) (u : ℝ) :
      power α σ κ (a n*u) + ↑((a n*u)*(-(0:ℝ))) * Complex.I =
        power α σ κ u / n := by
    rw [power_scale (hp n hn),hs n hn]
    simp [div_eq_mul_inv,mul_comm]
  simpa only [neg_zero,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using
    transfer _ α a (fun _ => 0) _ _ hex ha hp hs hz hphase t

/-- The index-one logarithmic phase requires κ log(n)
per summand under scale 1/n, with sign fixed by the definition of log_phase. -/
theorem logarithmic_limit (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (σ κ δ : ℝ)
    (hex : Tendsto (fun u => ‖charFun (P.map (X 0)) u -
      Complex.exp (logarithmic σ κ δ u)‖ / |u|) (𝓝 0) (𝓝 0)) :
    ∃ Q : ProbabilityMeasure ℝ,
      (∀ t, charFun (Q : Measure ℝ) t = Complex.exp (logarithmic σ κ δ t)) ∧
      TendstoInDistribution (fun (n : ℕ) ω => (n:ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, (X k ω - κ*Real.log n)) atTop id (fun _ => P) (Q : Measure ℝ) := by
  have hc : Continuous (logarithmic σ κ δ) := by
    unfold logarithmic
    have h := Real.continuous_mul_log
    exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id.abs)).add
      ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
        (continuous_const.mul h))).mul continuous_const)
  refine iid_exponent_limit hi hd (fun n => (n:ℝ)⁻¹) (fun n => κ * Real.log n)
    (logarithmic σ κ δ) (Complex.continuous_exp.comp hc).continuousAt ?_
  intro t
  have hm := (hd 0).aemeasurable_fst
  let : IsProbabilityMeasure (P.map (X 0)) := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have ht := transfer (P.map (X 0)) 1 (fun n => (n:ℝ)⁻¹) (fun n => κ * Real.log n)
    (logarithmic σ κ δ) (logarithmic σ κ δ) (by simpa only [Real.rpow_one] using hex)
    tendsto_inv_atTop_nhds_zero_nat
    (fun _ hn => inv_pos.mpr (Nat.cast_pos.mpr hn)) (fun _ _ => Real.rpow_one _)
    (by simp [logarithmic]) (fun _ hn t => log_phase σ κ δ t hn) t
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [← shifted,AEMeasurable.map_map_of_aemeasurable (g := fun x => x - κ*Real.log n) (measurable_id.sub_const _).aemeasurable hm]
  rfl

end Econometrics.Statistics.SkewLimit
end
