module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise box-kernel density estimation

For each bandwidth the window probability is
the only input from the observation law. A local Lipschitz bound on a density
controls its approximation to the density at the center. The target is fixed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology
noncomputable section
namespace Econometrics.Estimation.KernelDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {x h : ℝ}

/-- Average density in the symmetric window. -/
def windowMean (ν : Measure ℝ) (x h : ℝ) := ν.real (Icc (x-h) (x+h)) / (2*h)

/-- Box kernel with bandwidth h, normalized by window length. -/
def estimate (X : ℕ → Ω → ℝ) (x h : ℝ) (n : ℕ) (ω : Ω) :=
  ((n:ℝ)*(2*h))⁻¹ * ∑ i ∈ Finset.range n,
    (Icc (x-h) (x+h)).indicator (fun _ => (1:ℝ)) (X i ω)

/-- Local Lipschitz bias bound. The local density formula is required
only on the window in use. -/
theorem window_bias {ν : Measure ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L)
    (hi : IntegrableOn f (Icc (x-h) (x+h)))
    (hd : ν.real (Icc (x-h) (x+h)) = ∫ y in Icc (x-h) (x+h), f y)
    (hl : ∀ y ∈ Icc (x-h) (x+h), |f y - f x| ≤ L * |y-x|) :
    |windowMean ν x h - f x| ≤ L*h := by
  have he : volume.real (Icc (x-h) (x+h)) = 2*h := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hc (a : ℝ) : IntegrableOn (fun _ => a) (Icc (x-h) (x+h)) :=
    continuous_const.integrableOn_Icc
  have hb (y : ℝ) (hy : y ∈ Icc (x-h) (x+h)) : |f y - f x| ≤ L*h :=
    (hl y hy).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])) hL)
  have hlo := setIntegral_mono_on (hc (f x-L*h)) hi measurableSet_Icc
    (fun y hy => by linarith [(abs_le.mp (hb y hy)).1])
  have hup := setIntegral_mono_on hi (hc (f x+L*h)) measurableSet_Icc
    (fun y hy => by linarith [(abs_le.mp (hb y hy)).2])
  rw [setIntegral_const,smul_eq_mul,he] at hlo hup
  have hp : 0 < 2*h := by positivity
  rw [windowMean,hd,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith

variable {ν : Measure ℝ}

private def hit (X : ℕ → Ω → ℝ) (x h : ℝ) (i : ℕ) (ω : Ω) :=
  (Icc (x-h) (x+h)).indicator (fun _ => (1:ℝ)) (X i ω)

private theorem square (hm : ∀ i, Measurable (X i)) (x h : ℝ) (i : ℕ) :
    MemLp (hit X x h i) 2 μ := by
  refine MemLp.of_bound ((measurable_const.indicator measurableSet_Icc).comp
    (hm i)).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun ω => by
    change ‖hit X x h i ω‖ ≤ 1
    unfold hit
    by_cases he : X i ω ∈ Icc (x-h) (x+h) <;> simp [he]

omit [IsProbabilityMeasure μ] in
private theorem mean_hit (hm : ∀ i, Measurable (X i)) (hl : ∀ i, μ.map (X i) = ν)
    (x h : ℝ) (i : ℕ) :
    (∫ ω, hit X x h i ω ∂μ) = ν.real (Icc (x-h) (x+h)) := by
  rw [← hl i, measureReal_def, Measure.map_apply (hm i) measurableSet_Icc]
  have he : hit X x h i = (X i ⁻¹' Icc (x-h) (x+h)).indicator (fun _ => (1:ℝ)) := by
    ext ω
    simp [hit,indicator]
  rw [he, integral_indicator ((hm i) measurableSet_Icc), setIntegral_const,smul_eq_mul,mul_one]
  rfl

/-- Exact expectation, requiring a common marginal but no independence. -/
theorem expectation (hm : ∀ i, Measurable (X i)) (hl : ∀ i, μ.map (X i) = ν)
    (x h : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ ω, estimate X x h n ω ∂μ) = windowMean ν x h := by
  change (∫ ω, ((n:ℝ)*(2*h))⁻¹ * ∑ i ∈ Finset.range n, hit X x h i ω ∂μ) = _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
    (square (μ := μ) hm x h i).integrable (by norm_num))]
  simp only [mean_hit hm hl,Finset.sum_const,Finset.card_range,nsmul_eq_mul, windowMean]
  rw [mul_inv, mul_comm ((n:ℝ)⁻¹),mul_assoc,inv_mul_cancel_left₀ (by positivity),div_eq_inv_mul]

/-- Exact finite-row variance after scaling by n h. -/
theorem scaled_variance (hm : ∀ i, Measurable (X i)) (hl : ∀ i, μ.map (X i) = ν)
    (hind : iIndepFun X μ) (x : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*h * Var[estimate X x h n; μ] =
      windowMean ν x h / 2 * (1 - 2*h*windowMean ν x h) := by
  let p := ν.real (Icc (x-h) (x+h))
  have hi : iIndepFun (hit X x h) μ :=
    hind.comp (fun _ => (Icc (x-h) (x+h)).indicator (fun _ => (1:ℝ)))
      (fun _ => measurable_const.indicator measurableSet_Icc)
  have hv (i : ℕ) : Var[hit X x h i; μ] = p - p^2 := by
    have he : (hit X x h i)^2 = hit X x h i := by
      ext ω
      by_cases hω : X i ω ∈ Icc (x-h) (x+h) <;> simp [hit,hω]
    rw [variance_eq_sub (square hm x h i),he,mean_hit hm hl]
  have he : estimate X x h n = fun ω => ((n:ℝ)*(2*h))⁻¹ *
      (∑ i ∈ Finset.range n, hit X x h i) ω := by ext ω; simp [estimate,hit]
  rw [he,variance_const_mul,IndepFun.variance_sum (fun i _ => square hm x h i)
    (fun i _ j _ hij => hi.indepFun hij)]
  simp only [hv,Finset.sum_const,Finset.card_range,nsmul_eq_mul,windowMean,p]
  field_simp

/-- Pointwise smoothing consistency for shrinking positive windows.
The density need only be specified in a neighborhood of x. -/
theorem windowMean_limit {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n) {f : ℝ → ℝ} {L δ : ℝ} (hL : 0 ≤ L)
    (hδ : 0 < δ) (hi : IntegrableOn f (Icc (x-δ) (x+δ)))
    (hd : ∀ a, 0 < a → a ≤ δ →
      ν.real (Icc (x-a) (x+a)) = ∫ y in Icc (x-a) (x+a), f y)
    (hl : ∀ y ∈ Icc (x-δ) (x+δ), |f y - f x| ≤ L * |y-x|) :
    Tendsto (fun n => windowMean ν x (h n)) atTop (𝓝 (f x)) := by
  have ht := hh.const_mul L
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hp, hh.eventually (gt_mem_nhds hδ), ht.eventually (gt_mem_nhds hε)]
    with n hn hs hu
  have hs' : Icc (x-h n) (x+h n) ⊆ Icc (x-δ) (x+δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (window_bias hn hL (hi.mono_set hs') (hd _ hn hs.le)
    (fun y hy => hl y (hs' hy))) hu

/-- The n h scaled variance converges to half the limiting local average.
The box kernel has squared L² norm 1/2. -/
theorem variance_limit (hm : ∀ i, Measurable (X i)) (hl : ∀ i, μ.map (X i) = ν)
    (hind : iIndepFun X μ) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n) {v : ℝ}
    (hw : Tendsto (fun n => windowMean ν x (h n)) atTop (𝓝 v)) :
    Tendsto (fun (n : ℕ) => (n:ℝ)*h n * Var[estimate X x (h n) n; μ]) atTop (𝓝 (v/2)) := by
  have ht := (hw.div_const 2).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub ((hh.const_mul 2).mul hw))
  simp only [mul_zero, zero_mul, sub_zero, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n hn hn'
  exact (scaled_variance hm hl hind x hn hn').symm

/-- Pointwise consistency at any finite limit of the window means,
including a misspecified boundary target. -/
theorem consistency (hm : ∀ i, Measurable (X i)) (hl : ∀ i, μ.map (X i) = ν)
    (hind : iIndepFun X μ) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n)
    (hr : Tendsto (fun (n : ℕ) => (n:ℝ)*h n) atTop atTop) {v : ℝ}
    (hw : Tendsto (fun n => windowMean ν x (h n)) atTop (𝓝 v)) :
    TendstoInMeasure μ (fun n => estimate X x (h n) n) atTop (fun _ => v) := by
  have hv : Tendsto (fun n => Var[estimate X x (h n) n; μ]) atTop (𝓝 0) := by
    refine ((variance_limit hm hl hind hh hp hw).div_atTop hr).congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have h₂ (n : ℕ) : MemLp (estimate X x (h n) n) 2 μ :=
    (memLp_finsetSum (Finset.range n) (fun i _ => square (μ := μ) hm x (h n) i)).const_mul _
  refine tendstoInMeasure_iff_dist.mpr fun ε he => ?_
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hv.div_const ((ε/2)^2))
  simp only [zero_div, ENNReal.ofReal_zero, Function.comp_def] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [Metric.tendsto_nhds.mp hw _ (half_pos he),eventually_gt_atTop (0:ℕ)]
    with n hn hpos
  have hc := meas_ge_le_variance_div_sq (h₂ n) (half_pos he)
  rw [expectation hm hl x _ hpos] at hc
  refine (measure_mono ?_).trans hc
  intro ω hω
  change ε ≤ dist (estimate X x (h n) n ω) v at hω
  change ε/2 ≤ |estimate X x (h n) n ω - windowMean ν x (h n)|
  rw [← Real.dist_eq]
  change dist (windowMean ν x (h n)) v < ε/2 at hn
  linarith [dist_triangle (estimate X x (h n) n ω) (windowMean ν x (h n)) v]

end Econometrics.Estimation.KernelDensity

