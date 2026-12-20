module

public import Econometrics.Estimation.PartiallyLinear
public import Econometrics.Statistics.Sampling.HeldOutScores

/-!
# Score-specific product rates for fixed folds
-/

@[expose] public section

open MeasureTheory Filter Econometrics.Statistics.HeldOut
open scoped Topology BigOperators

namespace Econometrics.Estimation.CrossFitted

variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype K]

/-- Domination by a vanishing training-error bound gives convergence in probability. -/
theorem tendstoInMeasure_of_abs_le_bound (x bound : ℕ → Ω → ℝ)
    (hle : ∀ n ω, |x n ω| ≤ bound n ω)
    (h : TendstoInMeasure μ bound atTop (fun _ => 0)) :
    TendstoInMeasure μ x atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp h ε hε) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ dist (x n ω) 0 at hω
  change ε ≤ dist (bound n ω) 0
  simp only [Real.dist_eq, sub_zero] at hω ⊢
  exact (hω.trans (hle n ω)).trans (le_abs_self _)

open Econometrics.Estimation.PartiallyLinear in
/-- For the partially linear score, the fold bias is controlled by its cross rate
and its squared treatment-regression rate. Centered fold errors can be supplied
by the training-conditional Chebyshev theorem. -/
theorem tendsto_partiallyLinear_replacement
    {X : Type*} [MeasurableSpace X] (P : Measure X)
    (v ε : X → ℝ) (θ : ℝ) (hv : MemLp v 2 P) (he : MemLp ε 2 P)
    (hve : pairing P v ε = 0) (size : K → ℕ → ℕ)
    (dl dm : K → ℕ → Ω → X → ℝ)
    (hl : ∀ k n ω, MemLp (dl k n ω) 2 P) (hm : ∀ k n ω, MemLp (dm k n ω) 2 P)
    (hvl : ∀ k n ω, pairing P v (dl k n ω) = 0)
    (hvm : ∀ k n ω, pairing P v (dm k n ω) = 0)
    (hme : ∀ k n ω, pairing P (dm k n ω) ε = 0)
    (center : K → ℕ → Ω → ℝ)
    (hsize : ∀ k n, size k n ≤ n)
    (hcenter : ∀ k, TendstoInMeasure μ (fun n ω => Real.sqrt (size k n) * center k n ω)
      atTop (fun _ => 0))
    (hRate : ∀ k, TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      (Real.sqrt (pairing P (dm k n ω) (dm k n ω)) *
        Real.sqrt (pairing P (dl k n ω) (dl k n ω)) + |θ| * pairing P (dm k n ω) (dm k n ω)))
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n * ∑ k, ((size k n : ℝ)/n) *
      (center k n ω + pairing P (v - dm k n ω) (ε - dl k n ω + θ • dm k n ω)))
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_scaled_fold_replacement size center
    (fun k n ω => pairing P (v - dm k n ω) (ε - dl k n ω + θ • dm k n ω))
    hsize hcenter
  intro k
  apply tendstoInMeasure_of_abs_le_bound _ _ ?_ (hRate k)
  intro n ω
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (abs_bias_le P v ε _ _ θ hv he (hl k n ω) (hm k n ω) hve
      (hvl k n ω) (hvm k n ω) (hme k n ω)) (Real.sqrt_nonneg _)

end Econometrics.Estimation.CrossFitted
