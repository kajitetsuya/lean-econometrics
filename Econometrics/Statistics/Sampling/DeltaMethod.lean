module

public import Econometrics.Statistics.Sampling.ExperimentLimits
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# First-order delta method for measurable statistics

The derivative acts on the joint limit. The proof bounds the scaled remainder
on an event of arbitrarily high probability, then applies Slutsky's theorem.
See A. W. van der Vaart (1998), *Asymptotic Statistics*, Theorem 3.1.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Econometrics.Statistics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A relative derivative suffices when the probability of leaving the domain
vanishes. The rate bound and the fitted domains can be checked row by row. -/
theorem negligibleAlong_deltaWithin {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {P : (n : ℕ) → Measure (S n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : (n : ℕ) → S n → E} {x : E} {f : E → F} {D : E →L[ℝ] F}
    {r : ℕ → ℝ} {s : Set E} (hr : Tendsto r atTop atTop)
    (hT : BoundedAlong P (fun n ω => r n • (T n ω - x)))
    (hs : Tendsto (fun n => (P n).real {ω | T n ω ∉ s}) atTop (𝓝 0))
    (hf : HasFDerivWithinAt f D s x) :
    NegligibleAlong P (fun n ω => r n • (f (T n ω) - f x) - D (r n • (T n ω - x))) := by
  refine hT.local_bound (negligibleAlong_of_bounded_scaled_error (X := T) (x := x) hr hT)
    (fun n => {ω | T n ω ∉ s}) hs ?_
  intro K hK ε hε
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (hf.isLittleO.def (div_pos hε hK))
  refine ⟨δ,hδ,.of_forall fun n ω hin hn hd => ?_⟩
  have hm : T n ω ∈ s := not_not.mp hin
  have hb : T n ω ∈ Metric.ball x δ := by rwa [Metric.mem_ball, dist_eq_norm]
  rw [map_smul, ← smul_sub, norm_smul]
  calc
    _ ≤ ‖r n‖ * (ε / K * ‖T n ω - x‖) :=
      mul_le_mul_of_nonneg_left (hsmall ⟨hb,hm⟩) (norm_nonneg _)
    _ = ε / K * ‖r n • (T n ω - x)‖ := by rw [norm_smul, mul_left_comm]
    _ < ε / K * K := mul_lt_mul_of_pos_left hn (div_pos hε hK)
    _ = ε := div_mul_cancel₀ ε hK.ne'

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Within-domain delta method for row laws. Only a vanishing probability of
leaving the domain is required. The transform outside it can be arbitrary. -/
theorem tendstoInDistribution_deltaMethodWithin
    [SecondCountableTopology F] {T : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    {r : ℕ → ℝ} {x : E} {s : Set E} {f : E → F} {D : E →L[ℝ] F}
    (hr : Tendsto r atTop atTop)
    (ht : TendstoInDistribution (fun n ω => r n • (T n ω - x)) atTop Z μ ν)
    (hs : Tendsto (fun n => (μ n).real {ω | T n ω ∉ s}) atTop (𝓝 0))
    (hf : HasFDerivWithinAt f D s x)
    (hm : ∀ n, AEMeasurable (fun ω => r n • (f (T n ω) - f x)) (μ n)) :
    TendstoInDistribution (fun n ω => r n • (f (T n ω) - f x)) atTop
      (fun ω => D (Z ω)) μ ν :=
  tendstoInDistribution_of_negligibleAlong (ht.continuous_comp D.continuous) hm
    (negligibleAlong_deltaWithin hr (boundedAlong_of_tendstoInDistribution ht) hs hf)

/-- Ordinary delta method. An ambient derivative discharges domain membership. -/
theorem tendstoInDistribution_deltaMethod
    [SecondCountableTopology F] {T : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    {r : ℕ → ℝ} {x : E} {f : E → F} {D : E →L[ℝ] F}
    (hr : Tendsto r atTop atTop)
    (ht : TendstoInDistribution (fun n ω => r n • (T n ω - x)) atTop Z μ ν)
    (hf : HasFDerivAt f D x)
    (hm : ∀ n, AEMeasurable (fun ω => r n • (f (T n ω) - f x)) (μ n)) :
    TendstoInDistribution (fun n ω => r n • (f (T n ω) - f x)) atTop
      (fun ω => D (Z ω)) μ ν :=
  tendstoInDistribution_deltaMethodWithin (s := Set.univ)
    hr ht (by simp) hf.hasFDerivWithinAt hm

end Econometrics.Statistics
