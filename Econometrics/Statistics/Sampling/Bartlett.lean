module

public import Econometrics.Statistics.Sampling.MovingAverage
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! # Bartlett long-run covariance and zero-padded windows -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace Econometrics.Statistics

/-- A Bartlett window of length `B` puts weight `(B-h)/B` on lag `h < B`. -/
noncomputable def bartlettWeight (B h : ℕ) : ℝ := ((B - h : ℕ) : ℝ) / B

/-- The covariance matrix computed from supplied centered observations. -/
noncomputable def bartlettCovariance {ι : Type*} (x : ℕ → ι → ℝ) (n B : ℕ) (i j : ι) : ℝ :=
  (∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n,
    bartlettWeight B (max t s - min t s) * x t i * x s j) / n

/-- The zero-padded window ending at `a`, restricted to the observed prefix. -/
noncomputable def bartlettWindow {ι : Type*} (x : ℕ → ι → ℝ) (n B a : ℕ) (i : ι) : ℝ :=
  ∑ t ∈ Finset.range n, if t ≤ a ∧ a < t + B then x t i else 0

private theorem bartlettWindow_intersection (n B t s : ℕ) (ht : t < n) (_hs : s < n) :
    ((Finset.range (n + B - 1)).filter
        (fun a => (t ≤ a ∧ a < t + B) ∧ (s ≤ a ∧ a < s + B))).card =
      B - (max t s - min t s) := by
  have heq : (Finset.range (n + B - 1)).filter
      (fun a => (t ≤ a ∧ a < t + B) ∧ (s ≤ a ∧ a < s + B)) =
      Finset.Ico (max t s) (min t s + B) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, max_le_iff]
    constructor <;> intro h <;> omega
  rw [heq, Nat.card_Ico]
  omega

private theorem sum_window_pair (n B t s : ℕ) (ht : t < n) (hs : s < n) (u v : ℝ) :
    (∑ a ∈ Finset.range (n + B - 1),
      (if t ≤ a ∧ a < t + B then u else 0) *
      (if s ≤ a ∧ a < s + B then v else 0)) =
      ((B - (max t s - min t s) : ℕ) : ℝ) * u * v := by
  calc
    _ = ∑ a ∈ Finset.range (n + B - 1),
        if (t ≤ a ∧ a < t + B) ∧ (s ≤ a ∧ a < s + B) then u * v else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          split <;> split <;> simp_all
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        bartlettWindow_intersection n B t s ht hs]
      ring

/-- Each centered pair at distance `h` lies in exactly `B-h` windows, with natural
subtraction clipping the count at zero. All `n+B-1` window endpoints are included. -/
theorem bartlettCovariance_eq_window {ι : Type*} (x : ℕ → ι → ℝ) (n B : ℕ) (i j : ι) :
    bartlettCovariance x n B i j =
      (∑ a ∈ Finset.range (n + B - 1),
        bartlettWindow x n B a i * bartlettWindow x n B a j) / ((n : ℝ) * B) := by
  unfold bartlettCovariance bartlettWindow
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := Finset.range (n + B - 1)) (t := Finset.range n)]
  simp_rw [Finset.sum_comm (s := Finset.range (n + B - 1)) (t := Finset.range n)]
  have hinner (t s : ℕ) (ht : t ∈ Finset.range n) (hs : s ∈ Finset.range n) :=
    sum_window_pair n B t s (Finset.mem_range.mp ht) (Finset.mem_range.mp hs) (x t i) (x s j)
  simp only [bartlettWeight, div_eq_mul_inv, mul_inv_rev, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_mul, hinner t s ht hs]
  ring

/-- The window outer products give a symmetric covariance matrix. -/
theorem bartlettCovariance_symm {ι : Type*} (x : ℕ → ι → ℝ) (n B : ℕ) (i j : ι) :
    bartlettCovariance x n B i j = bartlettCovariance x n B j i := by
  simp only [bartlettCovariance_eq_window]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The quadratic form is a nonnegative sum of squared window projections. -/
theorem bartlettCovariance_posSemidef {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ)
    (n B : ℕ) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * bartlettCovariance x n B i j * v j := by
  let A := Finset.range (n + B - 1)
  let W := bartlettWindow x n B
  let d : ℝ := n * B
  let F (i j : ι) (a : ℕ) := v i * (W a i * W a j * d⁻¹) * v j
  calc
    0 ≤ ∑ a ∈ A, (∑ i, v i * W a i)^2 / d := Finset.sum_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = ∑ a ∈ A, ∑ i, ∑ j, F i j a := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [pow_two, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [F]
      ring
    _ = ∑ i, ∑ j, ∑ a ∈ A, F i j a := by
      rw [Finset.sum_comm (s := A) (t := (Finset.univ : Finset ι))]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [bartlettCovariance_eq_window, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_mul]
      rfl

/-- Scalar Bartlett estimate with the observed prefix mean removed from every score. -/
noncomputable def bartlettLRV {Ω : Type*} (score : ℕ → Ω → ℝ) (n B : ℕ) (ω : Ω) : ℝ :=
  bartlettCovariance (fun t (_ : Unit) => score t ω - scoreSampleMean score n ω) n B () ()

theorem bartlettLRV_nonneg {Ω : Type*} (score : ℕ → Ω → ℝ) (n B : ℕ) (ω : Ω) :
    0 ≤ bartlettLRV score n B ω := by
  simpa [bartlettLRV] using bartlettCovariance_posSemidef
    (fun t (_ : Unit) => score t ω - scoreSampleMean score n ω) n B (fun _ => 1)

theorem aemeasurable_bartlettLRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (score : ℕ → Ω → ℝ) (hm : ∀ t, AEMeasurable (score t) μ) (n B : ℕ) :
    AEMeasurable (bartlettLRV score n B) μ := by
  have hmean : AEMeasurable (scoreSampleMean score n) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ => hm i).div_const _
  unfold bartlettLRV bartlettCovariance
  exact (Finset.aemeasurable_fun_sum _ fun t _ =>
    Finset.aemeasurable_fun_sum _ fun s _ =>
      (((hm t).sub hmean).const_mul _).mul ((hm s).sub hmean)).div_const _

/-- Lag product average with the prefix sample mean removed and denominator `n`. -/
noncomputable def bartlettSampleLag {Ω : Type*} (score : ℕ → Ω → ℝ) (n h : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range (n - h),
    (score t ω - scoreSampleMean score n ω) * (score (t + h) ω - scoreSampleMean score n ω)) / n

/-- Factor two at positive lags accounts for the two orientations of a scalar pair. -/
noncomputable def bartlettLagWeight (B h : ℕ) : ℝ :=
  (if h = 0 then 1 else 2) * bartlettWeight B h

theorem bartlettLagWeight_nonneg (B h : ℕ) : 0 ≤ bartlettLagWeight B h := by
  unfold bartlettLagWeight bartlettWeight
  split <;> positivity

theorem bartlettLagWeight_le_two (B h : ℕ) : bartlettLagWeight B h ≤ 2 := by
  have hw : bartlettWeight B h ≤ 1 := by
    by_cases hb : B = 0
    · simp [hb, bartlettWeight]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).2
      simpa only [one_mul, Nat.cast_le] using (Nat.sub_le B h)
  unfold bartlettLagWeight
  split <;> linarith

private theorem sum_symmetric_pairs (f : ℕ → ℕ → ℝ) (hf : ∀ t s, f t s = f s t) (n : ℕ) :
    (∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s) =
      ∑ h ∈ Finset.range n, (if h = 0 then 1 else 2) *
        ∑ t ∈ Finset.range (n - h), f t (t + h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hleft :
        (∑ t ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), f t s) =
          (∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s) +
          ∑ t ∈ Finset.range (n + 1), (if t = n then 1 else 2) * f t n := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := f n),
        Finset.sum_range_succ (f := fun t => (if t = n then 1 else 2) * f t n)]
      simp_rw [Finset.sum_range_succ (f := f _), Finset.sum_add_distrib]
      have heq : (∑ s ∈ Finset.range n, f n s) = ∑ s ∈ Finset.range n, f s n :=
        Finset.sum_congr rfl fun s _ => hf n s
      have htwo : (∑ t ∈ Finset.range n, (if t = n then (1 : ℝ) else 2) * f t n) =
          2 * ∑ t ∈ Finset.range n, f t n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_range.mp ht).ne]
      rw [htwo, heq]
      simp
      ring
    have hnew :
        (∑ h ∈ Finset.range (n + 1), (if h = 0 then 1 else 2) *
          ∑ t ∈ Finset.range (n + 1 - h), f t (t + h)) =
        (∑ h ∈ Finset.range n, (if h = 0 then 1 else 2) *
          ∑ t ∈ Finset.range (n - h), f t (t + h)) +
        ∑ h ∈ Finset.range (n + 1), (if h = 0 then 1 else 2) * f (n - h) n := by
      have hsplit (h : ℕ) (hh : h ∈ Finset.range n) :
          (∑ t ∈ Finset.range (n + 1 - h), f t (t + h)) =
            (∑ t ∈ Finset.range (n - h), f t (t + h)) + f (n - h) n := by
        have hh' := Finset.mem_range.mp hh
        rw [show n + 1 - h = n - h + 1 by omega, Finset.sum_range_succ,
          show n - h + h = n by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun h =>
        (if h = 0 then 1 else 2) * f (n - h) n)]
      have hterm : (∑ h ∈ Finset.range n, (if h = 0 then 1 else 2) *
          ∑ t ∈ Finset.range (n + 1 - h), f t (t + h)) =
          (∑ h ∈ Finset.range n, (if h = 0 then 1 else 2) *
            ∑ t ∈ Finset.range (n - h), f t (t + h)) +
          ∑ h ∈ Finset.range n, (if h = 0 then 1 else 2) * f (n - h) n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h hh => by rw [hsplit h hh, mul_add]
      rw [hterm, show n + 1 - n = 1 by omega]
      simp [add_assoc]
    have hreflect :
        (∑ h ∈ Finset.range (n + 1), (if h = 0 then 1 else 2) * f (n - h) n) =
          ∑ t ∈ Finset.range (n + 1), (if t = n then 1 else 2) * f t n := by
      rw [← Finset.sum_range_reflect (fun t => (if t = n then 1 else 2) * f t n)]
      exact Finset.sum_congr rfl fun h hh => by
        have hh' := Finset.mem_range.mp hh
        have heq : n + 1 - 1 - h = n - h := by omega
        simp only [heq, show (n - h = n) ↔ h = 0 by omega]
    rw [hleft, hnew, hreflect, ih]

/-- The scalar estimator equals the sum of estimated lag covariances with Bartlett weights. -/
theorem bartlettLRV_eq_lagSum {Ω : Type*} (score : ℕ → Ω → ℝ) (n B : ℕ)
    (hB : B ≤ n) (ω : Ω) :
    bartlettLRV score n B ω = ∑ h ∈ Finset.range B, bartlettLagWeight B h *
      bartlettSampleLag score n h ω := by
  let x (t : ℕ) := score t ω - scoreSampleMean score n ω
  let f (t s : ℕ) := bartlettWeight B (max t s - min t s) * x t * x s
  have hf (t s : ℕ) : f t s = f s t := by
    simp only [f, max_comm t s, min_comm t s]
    ring
  change (∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s) / n = _
  rw [sum_symmetric_pairs f hf]
  rw [← Finset.sum_subset (Finset.range_mono hB) (fun h _ hn => ?_)]
  · simp only [bartlettLagWeight, bartlettSampleLag, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    have hw : max t (t + h) - min t (t + h) = h := by omega
    simp only [f, hw, x]
    ring
  · have hn' : B ≤ h := Nat.le_of_not_gt fun hlt => hn (Finset.mem_range.mpr hlt)
    have hz (t : ℕ) : f t (t + h) = 0 := by
      simp [f, bartlettWeight, Nat.sub_eq_zero_of_le hn']
    simp [hz]

/-- Bartlett-weighted sum of a scalar lag profile. -/
noncomputable def bartlettLagSum (γ : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑ h ∈ Finset.range B, bartlettLagWeight B h * γ h

/-- Absolute summability controls the covariance tail. As the window length grows,
the lag weights tend to one at zero and two at positive lags. -/
theorem tendsto_bartlettLagSum (γ : ℕ → ℝ) (hs : Summable (fun h => |γ h|)) :
    Tendsto (bartlettLagSum γ) atTop
      (𝓝 (∑' h, (if h = 0 then (1 : ℝ) else 2) * γ h)) := by
  have hw (h : ℕ) : Tendsto (fun B => bartlettWeight B h) atTop (𝓝 1) := by
    have hi : Tendsto (fun B : ℕ => (B : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hx : Tendsto (fun B : ℕ => 1 - (h : ℝ) * (B : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hi.const_mul (h : ℝ))
    refine hx.congr' ?_
    filter_upwards [eventually_gt_atTop h] with B hB
    rw [bartlettWeight, Nat.cast_sub hB.le, sub_div,
      div_self (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hB)).ne', div_eq_mul_inv]
  have hl := tendsto_tsum_of_dominated_convergence (f := fun B h => bartlettLagWeight B h * γ h)
      (g := fun h => (if h = 0 then (1 : ℝ) else 2) * γ h) (hs.mul_left 2)
      (fun h => by simpa only [bartlettLagWeight, mul_one] using
        ((hw h).const_mul (if h = 0 then (1 : ℝ) else 2)).mul_const (γ h))
      (Eventually.of_forall fun B h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bartlettLagWeight_nonneg B h)]
        exact mul_le_mul_of_nonneg_right (bartlettLagWeight_le_two B h) (abs_nonneg _))
  refine hl.congr fun B => ?_
  exact tsum_eq_sum fun h hh => by
    have hB : B ≤ h := Nat.le_of_not_gt fun hlt => hh (Finset.mem_range.mpr hlt)
    simp [bartlettLagWeight, bartlettWeight, Nat.sub_eq_zero_of_le hB]

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Transfer from uniform per-lag root mean-square error and a deterministic covariance
limit. Fixed and growing windows can both use this bound. -/
theorem tendstoInMeasure_bartlettLRV_of_lagError
    (score : ℕ → Ω → ℝ) (γ : ℕ → ℝ) (B : ℕ → ℕ) (err : ℕ → ℝ) (v : ℝ)
    (hlen : ∀ᶠ n in atTop, B n ≤ n)
    (hLp : ∀ᶠ n in atTop, ∀ h < B n, MemLp (bartlettSampleLag score n h) 2 μ)
    (herr : ∀ᶠ n in atTop, ∀ h < B n,
      lpNorm (fun ω => bartlettSampleLag score n h ω - γ h) 2 μ ≤ err n)
    (hrate : Tendsto (fun n => (2 : ℝ) * B n * err n) atTop (𝓝 0))
    (hpop : Tendsto (fun n => bartlettLagSum γ (B n)) atTop (𝓝 v)) :
    TendstoInMeasure μ (fun n => bartlettLRV score n (B n)) atTop (fun _ => v) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have hBound : Tendsto
      (fun n => ENNReal.ofReal (2 * B n * err n + |bartlettLagSum γ (B n) - v|))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
      (show Tendsto (fun n => 2 * B n * err n + |bartlettLagSum γ (B n) - v|)
          atTop (𝓝 0) by
        simpa only [sub_self, abs_zero, add_zero] using hrate.add ((hpop.sub_const v).abs))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlen, hLp, herr] with n hlen hLp herr
  let error (h : ℕ) (ω : Ω) := bartlettSampleLag score n h ω - γ h
  let s := Finset.range (B n)
  let weighted (h : ℕ) : Ω → ℝ := bartlettLagWeight (B n) h • error h
  have hlp (h : ℕ) (hh : h ∈ s) : MemLp (weighted h) 2 μ :=
    ((hLp h (Finset.mem_range.mp hh)).sub (memLp_const (γ h))).const_smul _
  have hsum := memLp_finsetSum' s hlp
  have hconst : MemLp (fun _ : Ω => bartlettLagSum γ (B n) - v) 2 μ := memLp_const _
  have heq : (bartlettLRV score n (B n) - fun _ => v) =
      (∑ h ∈ s, weighted h) + fun _ => bartlettLagSum γ (B n) - v := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, weighted, error, Pi.smul_apply,
      smul_eq_mul, mul_sub, s, Finset.sum_sub_distrib, bartlettLagSum,
      bartlettLRV_eq_lagSum score n (B n) hlen]
    ring
  have hsumBound : lpNorm (∑ h ∈ s, weighted h) 2 μ ≤ 2 * B n * err n := by
    refine (lpNorm_sum_le hlp (by norm_num)).trans ?_
    calc
      _ ≤ ∑ h ∈ s, 2 * err n := by
        apply Finset.sum_le_sum
        intro h hh
        simp only [weighted, lpNorm_const_smul]
        have hs : (‖bartlettLagWeight (B n) h‖₊ : ℝ) ≤ 2 := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (bartlettLagWeight_nonneg (B n) h)] using
            bartlettLagWeight_le_two (B n) h
        exact (mul_le_mul_of_nonneg_right hs lpNorm_nonneg).trans
          (mul_le_mul_of_nonneg_left (herr h (Finset.mem_range.mp hh)) (by norm_num))
      _ = _ := by simp only [s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [heq, ← ENNReal.ofReal_toReal (hsum.add hconst).eLpNorm_ne_top]
  apply ENNReal.ofReal_le_ofReal
  rw [toReal_eLpNorm]
  refine (lpNorm_add_le hsum (by norm_num)).trans (add_le_add hsumBound ?_)
  rw [lpNorm_const' (by norm_num) (by norm_num)]
  simp [Real.norm_eq_abs]

/-- If each of the finitely many sample lag covariances converges in mean square,
the fixed-window limit retains the original Bartlett weights. -/
theorem tendstoInMeasure_bartlettLRV_fixed
    (score : ℕ → Ω → ℝ) (γ : ℕ → ℝ) (B : ℕ)
    (hLp : ∀ᶠ n in atTop, ∀ h < B, MemLp (bartlettSampleLag score n h) 2 μ)
    (hLag : ∀ h < B, Tendsto (fun n =>
      lpNorm (fun ω => bartlettSampleLag score n h ω - γ h) 2 μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n => bartlettLRV score n B) atTop (fun _ => bartlettLagSum γ B) := by
  let e (n h : ℕ) := lpNorm (fun ω => bartlettSampleLag score n h ω - γ h) 2 μ
  let err (n : ℕ) := ∑ h ∈ Finset.range B, e n h
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range B) fun h hh => hLag h (Finset.mem_range.mp hh)
  apply tendstoInMeasure_bartlettLRV_of_lagError score γ (fun _ => B) err
    (bartlettLagSum γ B) (eventually_ge_atTop B) hLp ?_ ?_ tendsto_const_nhds
  · exact Eventually.of_forall fun n h hh => Finset.single_le_sum
      (f := e n) (fun _ _ => lpNorm_nonneg) (Finset.mem_range.mpr hh)
  · simpa only [mul_zero] using hErr.const_mul ((2 : ℝ) * B)

/-- Increasing windows consistently estimate the full long-run scalar covariance when
the lag covariances are absolutely summable and the aggregate sample error vanishes. -/
theorem tendstoInMeasure_bartlettLRV_growing
    (score : ℕ → Ω → ℝ) (γ : ℕ → ℝ) (B : ℕ → ℕ) (err : ℕ → ℝ)
    (hB : Tendsto B atTop atTop) (hlen : ∀ᶠ n in atTop, B n ≤ n)
    (hγ : Summable (fun h => |γ h|))
    (hLp : ∀ᶠ n in atTop, ∀ h < B n, MemLp (bartlettSampleLag score n h) 2 μ)
    (herr : ∀ᶠ n in atTop, ∀ h < B n,
      lpNorm (fun ω => bartlettSampleLag score n h ω - γ h) 2 μ ≤ err n)
    (hrate : Tendsto (fun n => (2 : ℝ) * B n * err n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n => bartlettLRV score n (B n))
      atTop (fun _ => ∑' h, (if h = 0 then (1 : ℝ) else 2) * γ h) :=
  tendstoInMeasure_bartlettLRV_of_lagError score γ B err _ hlen hLp herr hrate
    ((tendsto_bartlettLagSum γ hγ).comp hB)

end Limits

end Econometrics.Statistics
