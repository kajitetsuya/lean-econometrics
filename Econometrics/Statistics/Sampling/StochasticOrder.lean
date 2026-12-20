module

public import Econometrics.Statistics.Sampling.VaryingOrder

/-!
# Boundedness in probability

For sequences on a fixed probability space, the norm-tail definition of Oₚ(1)
works without independence. We express oₚ(1) directly by convergence in measure.
See van der Vaart (1998), *Asymptotic Statistics*, §2.2.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Econometrics.Statistics

variable {Ω E F G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {X : ℕ → Ω → E} {Y : ℕ → Ω → F}

/-- For any positive error probability a fixed radius controls all sufficiently late tails. -/
abbrev BoundedInProbability (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → E) : Prop :=
  BoundedAlong (fun _ => μ) X

/-- A bound on the event where the first input is bounded and the second is close
to its limit suffices to control a remainder, even when the inputs are dependent. -/
theorem BoundedInProbability.tendstoInMeasure_of_local_bound
    (hX : BoundedInProbability μ X) {y : F}
    (hY : TendstoInMeasure μ Y atTop (fun _ => y)) {R : ℕ → Ω → G}
    (hbound : ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n ω, ‖X n ω‖ < K → dist (Y n ω) y < δ → ‖R n ω‖ < ε) :
    TendstoInMeasure μ R atTop (fun _ => 0) := by
  have hy : NegligibleAlong (fun _ => μ) (fun n ω => Y n ω - y) :=
    tendstoInMeasure_iff_measureReal_norm.mp hY
  apply negligibleAlong_const_iff.mp
  refine BoundedAlong.local_bound hX hy (fun _ => ∅) (by simp) ?_
  intro K hK ε he
  obtain ⟨δ, hd, h⟩ := hbound K hK ε he
  exact ⟨δ, hd, .of_forall fun n ω _ hx hw => h n ω hx (by rwa [dist_eq_norm])⟩

/-- Continuous bilinear maps send a bounded and a negligible sequence to a negligible one. -/
theorem BoundedInProbability.bilinear [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (hX : BoundedInProbability μ X) (hY : TendstoInMeasure μ Y atTop (fun _ => 0))
    (B : E →L[ℝ] F →L[ℝ] G) :
    TendstoInMeasure μ (fun n ω => B (X n ω) (Y n ω)) atTop (fun _ => 0) := by
  exact negligibleAlong_const_iff.mp (BoundedAlong.bilinear hX
    (negligibleAlong_const_iff.mpr hY) B)

/-- A diverging deterministic normalization and bounded scaled error imply consistency. -/
theorem tendstoInMeasure_of_bounded_scaled_error [NormedSpace ℝ E]
    {r : ℕ → ℝ} {x : E} (hr : Tendsto r atTop atTop)
    (h : BoundedInProbability μ (fun n ω => r n • (X n ω - x))) :
    TendstoInMeasure μ X atTop (fun _ => x) := by
  exact tendstoInMeasure_iff_measureReal_norm.mpr
    (negligibleAlong_of_bounded_scaled_error (X := X) (x := x) hr h)

end Econometrics.Statistics
