module

public import Econometrics.Causal.NoisyDesign
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential tilt through the noisy experiment

Here both conditional probabilities
are constant across strata. The tilted law changes both assignment and
treated outcome probabilities. X retains equal weights. -/

@[expose] public section
open MeasureTheory Filter Real
open scoped Topology
namespace Econometrics.NoisyAdjustment.Tilt
noncomputable section

def p (_ : Bool) : ℝ := 3/4
def m (_ : Bool) : ℝ := 1/4
theorem hp : Valid p := by intro x; norm_num [p]
theorem hm : Valid m := by intro x; norm_num [m]
def S (z : Obs) := 2 * influence p m z
def Z (u : ℝ) := 3/16 * exp (2*u) + 9/16 * exp ((-2/3)*u) + 1/4
def M (u : ℝ) := exp (2*u) / (exp (2*u) + 3 * exp ((-2/3)*u))

theorem Z_pos (u : ℝ) : 0 < Z u := by unfold Z; positivity

theorem mgf_eq (u : ℝ) : (∫ z, exp (u * S z) ∂law hp hm) = Z u := by
  rw [expectation]
  norm_num [target, cell, S, influence, score, bit, p, m, Z, mul_comm u]
  ring

theorem mean_zero : (∫ z, S z ∂law hp hm) = 0 := by
  rw [expectation]
  norm_num [target, cell, S, influence, score, bit, p, m]

theorem second : (∫ z, S z ^ 2 ∂law hp hm) = 1 := by
  rw [expectation]
  norm_num [target, cell, S, influence, score, bit, p, m]

/-- Tilted treated risk in each stratum, evaluated as a ratio of tilted
joint masses. Averaging these identical risks leaves M unchanged. -/
theorem tilted_risk (u : ℝ) (x : Bool) :
    (∫ z, (if z.1 = x ∧ z.2.1 = true then bit z.2.2 else 0) *
        exp (u * S z) / Z u ∂law hp hm) /
      (∫ z, (if z.1 = x ∧ z.2.1 = true then 1 else 0 : ℝ) *
        exp (u * S z) / Z u ∂law hp hm) = M u := by
  rw [expectation, expectation]
  have hz := Z_pos u
  cases x <;> norm_num [target, cell, S, influence, score, bit, p, m, M, mul_comm u] <;>
    field_simp

private theorem dexp (a u : ℝ) :
    HasDerivAt (fun v => exp (a*v)) (exp (a*u) * a) u := by
  simpa using ((hasDerivAt_id' u).const_mul a).exp

theorem M_zero : M 0 = target m := by norm_num [M, target, m]

theorem M_deriv : HasDerivAt M (1/2) 0 := by
  have h := dexp 2 0
  have g := (dexp (-2/3) 0).const_mul 3
  have H := h.div (h.add g) (by norm_num [Pi.add_apply])
  convert H using 1
  all_goals first | rfl | norm_num [Pi.add_apply]

private def DZ (u : ℝ) := 3/16 * (exp (2*u) * 2) + 9/16 * (exp ((-2/3)*u) * (-2/3))
private theorem Z_deriv (u : ℝ) : HasDerivAt Z (DZ u) u := by
  exact (((dexp 2 u).const_mul (3/16)).add
    ((dexp (-2/3) u).const_mul (9/16))).add_const (1/4)

private theorem DZ_deriv : HasDerivAt DZ 1 0 := by
  have H := (((dexp 2 0).mul_const 2).const_mul (3/16)).add
    (((dexp (-2/3) 0).mul_const (-2/3)).const_mul (9/16))
  convert H using 1
  all_goals first | rfl | norm_num

private theorem log_ratio :
    Tendsto (fun u => log (Z u) / u^2) (𝓝[≠] (0:ℝ)) (𝓝 (1/2)) := by
  have hd : HasDerivAt (fun u => DZ u / Z u) 1 0 := by
    have H := DZ_deriv.div (Z_deriv 0) (Z_pos 0).ne'
    have hz : Z 0 = 1 := by norm_num [Z]
    have hg : DZ 0 = 0 := by norm_num [DZ]
    rw [hz, hg] at H
    norm_num at H
    exact H
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u => DZ u / Z u)
    (g' := fun u => 2*u) (Eventually.of_forall fun u => (Z_deriv u).log (Z_pos u).ne')
    (Eventually.of_forall fun u => by simpa using hasDerivAt_pow 2 u) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_ne_zero (by norm_num) hu
  · have H := ((Z_deriv 0).log (Z_pos 0).ne').continuousAt.continuousWithinAt
      (s := {(0:ℝ)}ᶜ)
    simpa [ContinuousWithinAt, show Z 0 = 1 by norm_num [Z]] using H
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := {(0:ℝ)}ᶜ) (hasDerivAt_pow 2 (0:ℝ)).continuousAt.tendsto)
  · have H := (hasDerivAt_iff_tendsto_slope_zero.mp hd).div_const 2
    simp only [zero_add, show DZ 0 = 0 by norm_num [DZ], zero_div, sub_zero, smul_eq_mul] at H
    exact H.congr' (Eventually.of_forall fun u => by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

private theorem local_path {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => t / √(n:ℝ)) atTop (𝓝[≠] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_ne_zero ht (by positivity)

theorem log_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * log (Z (t / √(n:ℝ)))) atTop (𝓝 (t^2/2)) := by
  by_cases ht : t = 0
  · simp [ht, show Z 0 = 1 by norm_num [Z]]
  have H := (log_ratio.comp (local_path ht)).mul_const (t^2)
  rw [show (1:ℝ)/2 * t^2 = t^2/2 by ring] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

theorem shift_limit (t : ℝ) :
    Tendsto (fun n : ℕ => √(n:ℝ) * (M (t / √(n:ℝ)) - target m)) atTop (𝓝 (t/2)) := by
  by_cases ht : t = 0
  · simp [ht, M_zero]
  have H := ((hasDerivAt_iff_tendsto_slope_zero.mp M_deriv).comp (local_path ht)).mul_const t
  rw [show (1:ℝ)/2 * t = t/2 by ring] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, smul_eq_mul, zero_add, M_zero]
  field_simp

end
end Econometrics.NoisyAdjustment.Tilt
