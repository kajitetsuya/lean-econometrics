module

import Econometrics.Statistics.Sampling.CovarianceRange
import Econometrics.Estimation.ScalarIVExample
import Mathlib.Tactic.NormNum

/-! # The diagonal bound and a persistent common shock -/

open Econometrics.Statistics Econometrics.Estimation MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Examples.CovarianceRange

theorem uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (V : ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hv : ∀ i, Var[X i; μ] ≤ V) (hc : ∀ i j, i < j → cov[X i, X j; μ] = 0)
    (n : ℕ) (hn : 0 < n) :
    Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω; μ] ≤ V / n := by
  simpa using covarianceRange_variance X 0 V hX hv hc n hn

def coin := bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
local instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def X (_ : ℕ) : Bool → ℝ := scalarIVSign

theorem centered (i : ℕ) : (∫ ω, X i ω ∂coin) = 0 := by
  norm_num [X, coin, integral_bernoulliMeasure, scalarIVSign]

theorem persistent (i j : ℕ) : cov[X i, X j; coin] = 1 := by
  change cov[X i, X i; coin] = _
  rw [covariance_self (measurable_of_finite _).aemeasurable,
      variance_eq_integral (measurable_of_finite _).aemeasurable, centered]
  have he : ({false, true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  simp [X, scalarIVSign]
  rw [he, measureReal_def, measure_univ, ENNReal.toReal_one]

theorem fails :
    ¬ TendstoInMeasure coin (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop (fun _ => 0) := by
  intro h
  have hlim := tendstoInMeasure_iff_measureReal_norm.mp h 1 zero_lt_one
  obtain ⟨n,hn,hh⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually_lt_const zero_lt_one)).exists
  have he : {ω | 1 ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - 0‖} = Set.univ := by
    ext ω
    simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0), sub_zero]
    cases ω <;> norm_num [scalarIVSign]
  rw [he] at hh
  rw [measureReal_def, measure_univ, ENNReal.toReal_one] at hh
  exact (lt_irrefl _) hh

#print axioms uncorrelated
#print axioms persistent
#print axioms fails
#print axioms covarianceRange_variance
#print axioms covarianceRange_lln
#print axioms covarianceRange_centered_lln
#print axioms indepFun_triplet
#print axioms identDistrib_triplet

end Econometrics.Examples.CovarianceRange
