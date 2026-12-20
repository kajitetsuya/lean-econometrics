module

import Econometrics.Estimation.ApproximateRoot
import Econometrics.Estimation.ScalarIVExample
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A nonlinear approximate estimating equation under a fair-sign sample law

Fit sinh(t) + X̄ₙ = 1/n. The score and rate calculations use the fair-sign
central limit theorem. The derivative is evaluated at zero.
-/

open Econometrics.Statistics Econometrics.Estimation MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

noncomputable section
namespace Econometrics.Examples.ApproximateSinh

abbrev Sample := ℕ → Bool

def coin := bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)

local instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def law : Measure Sample := Measure.infinitePi (fun _ : ℕ => coin)

local instance : IsProbabilityMeasure law := by unfold law; infer_instance

def sign (i : ℕ) (ω : Sample) := scalarIVSign (ω i)

theorem sign_measurable (i : ℕ) : Measurable (sign i) :=
  (measurable_of_finite scalarIVSign).comp (measurable_pi_apply i)

theorem sign_clt :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, sign i ω)
      atTop id (fun _ => law) (gaussianReal 0 1) := by
  have hd (k : ℕ) : IdentDistrib (fun ω : Sample => ω k) id law coin := by
    refine ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) k).map_eq
  have hs : Measurable scalarIVSign := measurable_of_finite _
  have hZ : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  refine tendstoInDistribution_inv_sqrt_mul_sum (X := sign) hZ ?_ ?_ ?_ ?_
  · have h := ((hd 0).comp hs).integral_eq
    change (∫ ω, sign 0 ω ∂law) = _ at h
    rw [h]
    norm_num [Function.comp_def, coin, integral_bernoulliMeasure, scalarIVSign]
  · change (∫ ω, sign 0 ω ^ 2 ∂law) = 1
    simp [sign, scalarIVSign]
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => scalarIVSign)
      (fun _ => hs)
  · exact fun i => ((hd i).trans (hd 0).symm).comp hs

abbrev mean := scalarIVMean sign
def tol (n : ℕ) : ℝ := (n : ℝ)⁻¹
def fit (n : ℕ) (ω : Sample) := Real.arsinh (tol n - mean n ω)
def score (n : ℕ) (ω : Sample) (t : ℝ) := Real.sinh t + mean n ω
def rate (n : ℕ) := Real.sqrt n
def J := ContinuousLinearEquiv.refl ℝ ℝ

theorem rate_tendsto : Tendsto rate atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem mean_meas (n : ℕ) : Measurable (mean n) := by
  have h := sign_measurable
  unfold mean scalarIVMean
  fun_prop

theorem fit_meas (n : ℕ) : Measurable (fit n) :=
  Real.continuous_arsinh.measurable.comp (measurable_const.sub (mean_meas n))

theorem mean_clt :
    TendstoInDistribution (fun n ω => rate n • (mean n ω - (0:ℝ)))
      atTop id (fun _ => law) (gaussianReal 0 1) := by
  have hscale (n : ℕ) (ω : Sample) :
      rate n * scalarIVMean sign n ω = (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, sign i ω := by
    by_cases hn : n = 0
    · simp [hn, rate, scalarIVMean]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : 0 < (n : ℝ))).ne'
    unfold rate scalarIVMean
    field_simp
    rw [Real.sq_sqrt (by positivity), mul_comm]
  simpa only [smul_eq_mul, sub_zero, mean, hscale] using sign_clt

theorem consistent : TendstoInMeasure law fit atTop (fun _ => 0) := by
  have hm : TendstoInMeasure law mean atTop (fun _ => 0) :=
    tendstoInMeasure_of_bounded_scaled_error rate_tendsto
      (boundedAlong_of_tendstoInDistribution mean_clt)
  refine tendstoInMeasure_of_approximate_root (θ := 0) (ψ := Real.sinh) (ψn := score)
    (U := fun n ω => |mean n ω|) (R := fun n _ => tol n)
    Real.sinh_zero ?_
    ?_ ?_ ?_ ?_
  · intro ε hε
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs, Real.abs_sinh]
    exact ht.trans (Real.self_le_sinh_iff.mpr (abs_nonneg _))
  · exact fun n => Filter.Eventually.of_forall fun ω t => by
      simp [score, Real.norm_eq_abs]
  · exact fun n => Filter.Eventually.of_forall fun ω => by
      simp [score, fit, tol]
  · simpa using tendstoInMeasure_continuousAt_const (f := fun x : ℝ => |x|) hm
      continuous_abs.continuousAt
  · exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

theorem derivative : HasFDerivAt Real.sinh J.toContinuousLinearMap 0 := by
  rw [hasFDerivAt_iff_hasDerivAt]
  simpa [J] using Real.hasDerivAt_sinh 0

theorem scaled_fit : TendstoInMeasure law
    (fun n ω => rate n • score n ω (fit n ω)) atTop (fun _ => 0) := by
  have he : (fun n ω => rate n • score n ω (fit n ω)) =
      (fun n (_ : Sample) => (rate n)⁻¹) := by
    funext n ω
    simp only [score, fit, Real.sinh_arsinh, sub_add_cancel, smul_eq_mul, rate, tol]
    by_cases hn : n = 0
    · simp [hn]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : 0 < (n : ℝ))).ne'
    field_simp
    exact Real.sq_sqrt (by positivity)
  rw [he]
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ => tendsto_inv_atTop_zero.comp rate_tendsto)

theorem increment : TendstoInMeasure law
    (fun n ω => rate n • (score n ω (fit n ω) - score n ω 0 -
      (Real.sinh (fit n ω) - Real.sinh 0))) atTop (fun _ => 0) := by
  have h : ∀ n ω, score n ω (fit n ω) - score n ω 0 - (Real.sinh (fit n ω) - Real.sinh 0) = 0 := by
    intros
    unfold score
    ring
  simp only [h, smul_zero]
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ => tendsto_const_nhds)

theorem score_clt :
    TendstoInDistribution (fun n ω => rate n • score n ω 0)
      atTop id (fun _ => law) (gaussianReal 0 1) := by
  simpa only [score, Real.sinh_zero, zero_add, sub_zero] using mean_clt

/-- A nonlinear root with nonzero fitting error of order 1/n. Its leading error
is minus the empirical sign mean on the square-root scale. -/
theorem linearization :
    TendstoInMeasure law (fun n ω => rate n * fit n ω + rate n * mean n ω)
      atTop (fun _ => 0) := by
  have hb := boundedAlong_of_tendstoInDistribution
    (score_clt.continuous_comp (g := fun x => -(J.symm x)) (by fun_prop))
  simpa [score, J, smul_eq_mul] using
    approximate_root_linearization J derivative Real.sinh_zero consistent hb scaled_fit increment

theorem limit :
    TendstoInDistribution (fun n ω => rate n * fit n ω)
      atTop (fun z : ℝ => -z) (fun _ => law) (gaussianReal 0 1) := by
  simpa [J, smul_eq_mul] using
    approximate_root_limit J derivative Real.sinh_zero consistent score_clt scaled_fit increment
      (fun n => (fit_meas n).aemeasurable)

#print axioms consistent
#print axioms scaled_fit
#print axioms increment
#print axioms linearization
#print axioms limit
#print axioms approximate_root_gaussian
#print axioms approximate_root_covariance
end Econometrics.Examples.ApproximateSinh
