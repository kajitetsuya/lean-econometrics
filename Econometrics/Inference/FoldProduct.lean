module

public import Econometrics.Inference.CrossFittedScore

/-! # Cross-fitted replacement from conditional risk and product rates

Local derivation. The two risks can be random norms on an arbitrary
evaluation space. For augmented means use the L² norms from augmented_bias.
The centered-tail premise is supplied by the held-out product-law calculation.
-/

@[expose] public section
open Filter MeasureTheory Econometrics.Statistics.HeldOut
namespace Econometrics.Estimation.CrossFitted

/-- The learned-score remainder is a conclusion. No restrictions across
training folds, no finite support of the data or parametric rate for either
individual risk. The number of folds is fixed. -/
theorem replacement_of_product {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (size : K → ℕ → ℕ) (center bias risk a b : K → ℕ → Ω → ℝ)
    (hsize : ∀ k n, size k n ≤ n)
    (hRisk : ∀ k, TendstoInMeasure μ (risk k) atTop (fun _ => 0))
    (hTail : ∀ k n ε v, 0 < ε → 0 < v →
      μ.real {ω | ε ≤ |Real.sqrt (size k n) * center k n ω|} ≤
        μ.real {ω | v ≤ |risk k n ω|} + v / ε ^ 2)
    (hBias : ∀ k n ω, |bias k n ω| ≤ a k n ω * b k n ω)
    (hProd : ∀ k, TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt n * (a k n ω * b k n ω)) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * ∑ k, ((size k n : ℝ) / n) * (center k n ω + bias k n ω))
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_scaled_fold_replacement size center bias hsize
  · exact fun k => tendstoInMeasure_centered_of_tail _ _ (hRisk k) (hTail k)
  intro k
  have hp := hProd k
  rw [tendstoInMeasure_iff_measureReal_norm] at hp ⊢
  simp only [sub_zero, Real.norm_eq_abs] at hp ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hp ε hε)
    (fun _ => measureReal_nonneg) ?_
  intro n
  refine measureReal_mono ?_
  intro ω hw
  change ε ≤ |Real.sqrt n * bias k n ω| at hw
  change ε ≤ |Real.sqrt n * (a k n ω * b k n ω)|
  refine hw.trans ?_
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((hBias k n ω).trans (by rw [← abs_mul]; exact le_abs_self _))
    (Real.sqrt_nonneg _)

end Econometrics.Estimation.CrossFitted
