module

public import Econometrics.Inference.PartialIdentification.Calibration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric resampling at the absolute-value kink

The observation is x = θ + Z/r
and a parametric redraw from the fitted model is x + U/s. For each fixed
data realization z, U has the standard normal reference law. Equal r and s
give the ordinary parametric procedure. The target functional |θ| is the
maximum of θ and −θ. The distributional statements concern the centered,
scaled error of that functional. No empirical resampling is involved.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Econometrics.Inference.KinkBootstrap

open Econometrics.Statistics
noncomputable section

/-- The scaled error from a location draw at precision r. -/
def pivot (θ r u : ℝ) := r * (|θ + u/r| - |θ|)

/-- Conditional on Z=z, the redraw uses a fresh standard normal u. -/
def redraw (θ r s z u : ℝ) := pivot (θ + z/r) s u

theorem pivot_eq (θ u : ℝ) {r : ℝ} (hr : 0 < r) :
    pivot θ r u = |r*θ + u| - |r*θ| := by
  have h : r * θ + u = r * (θ + u/r) := by rw [mul_add,mul_div_cancel₀ _ hr.ne']
  rw [pivot,h,abs_mul,abs_mul,abs_of_pos hr,mul_sub]

/-- At the tie the target has the folded normal distribution for every positive r. -/
theorem pivot_zero (u : ℝ) {r : ℝ} (hr : 0 < r) : pivot 0 r u = |u| := by
  simp [pivot_eq _ _ hr]

/-- Conditional CDF at a specified threshold, evaluated under the fresh Gaussian draw. -/
def conditionalCDF (θ r s z c : ℝ) : ℝ :=
  (gaussianReal 0 1).real {u | redraw θ r s z u ≤ c}

private theorem mass_pos {x y : ℝ} (h : x < y) :
    0 < (gaussianReal 0 1).real (Icc x y) := by
  rw [normalCDF_Icc h.le]
  exact sub_pos.mpr (strictMono_normalCDF h)

/-- At the continuity point −1/2 of the folded normal, the conditional CDF
for an equal-precision redraw does not converge in probability to zero.
The event of a large discrepancy has probability bounded below uniformly.
Local Gaussian counterexample. -/
theorem ordinary_fails {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    ¬ TendstoInMeasure (gaussianReal 0 1)
      (fun n z => conditionalCDF 0 (r n) (r n) z (-1/2)) atTop (fun _ => 0) := by
  let G := gaussianReal 0 1
  let δ := G.real (Icc (-1) (-1/2))
  have hd : 0 < δ := mass_pos (by norm_num)
  have hp : 0 < G.real (Icc 1 2) := mass_pos (by norm_num)
  intro h
  have ht := tendstoInMeasure_iff_measureReal_dist.mp h δ hd
  obtain ⟨n,hn,hsmall⟩ := ((hr.eventually (eventually_gt_atTop 0)).and
    (ht.eventually (gt_mem_nhds hp))).exists
  apply (not_le.mpr hsmall)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change δ ≤ dist (conditionalCDF 0 (r n) (r n) z (-1/2)) 0
  rw [Real.dist_eq, sub_zero]
  refine le_trans ?_ (le_abs_self _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro u hu
  change redraw 0 (r n) (r n) z u ≤ -1/2
  rw [redraw,pivot_eq _ _ hn,zero_add,mul_div_cancel₀ _ hn.ne',
    abs_of_nonneg (show 0 ≤ z+u by linarith [hz.1,hu.1]),
    abs_of_nonneg (show 0 ≤ z by linarith [hz.1])]
  linarith [hu.2]

/-- For a consistent sequence of centers converging to a nonzero θ the
conditional distribution has the same limit as the target statistic.
This includes the fixed center and the ordinary parametric plug-in center. -/
theorem separated {θ : ℝ} (hne : θ ≠ 0) {m s : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 θ))
    (hs : Tendsto s atTop atTop) :
    TendstoInDistribution (fun n => pivot (m n) (s n)) atTop
      (fun u => if 0 < θ then u else -u) (fun _ => gaussianReal 0 1) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun n => by unfold pivot; fun_prop) ?_ (ae_of_all _ fun u => ?_)
  · split_ifs <;> fun_prop
  have hh : Tendsto (fun n => m n + u / s n) atTop (𝓝 θ) := by
    simpa only [add_zero] using hm.add (tendsto_const_nhds.div_atTop hs (a := u))
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with h|h
  · filter_upwards [hm.eventually (gt_mem_nhds h), hh.eventually (gt_mem_nhds h),
      hs.eventually (eventually_gt_atTop 0)] with n hn hy hs'
    rw [pivot,abs_of_neg hy,abs_of_neg hn,ite_eq_right h.not_gt,
      show -(m n + u / s n) - -m n = -(u/s n) by ring, mul_neg,mul_div_cancel₀ _ hs'.ne']
  · filter_upwards [hm.eventually (lt_mem_nhds h), hh.eventually (lt_mem_nhds h),
      hs.eventually (eventually_gt_atTop 0)] with n hn hy hs'
    rw [pivot,abs_of_pos hy,abs_of_pos hn,ite_eq_left h,add_sub_cancel_left,
      mul_div_cancel₀ _ hs'.ne']

/-- With s/r tending to zero and s diverging, for every fixed realization z
the conditional law converges weakly to the folded normal at the tie.
Local reduced-precision resampling result. -/
theorem smaller_valid {r s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => s n / r n) atTop (𝓝 0)) (z : ℝ) :
    TendstoInDistribution (fun n => redraw 0 (r n) (s n) z) atTop
      (fun u => |u|) (fun _ => gaussianReal 0 1) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun n => by unfold redraw pivot; fun_prop) (by fun_prop) (ae_of_all _ fun u => ?_)
  have hh := hratio.mul_const z
  rw [zero_mul] at hh
  have ht := (hh.add_const u).abs.sub hh.abs
  rw [zero_add,abs_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  rw [redraw,pivot_eq _ _ hn,zero_add,show s n * (z/r n) = s n/r n * z by ring]

end
end Econometrics.Inference.KinkBootstrap
