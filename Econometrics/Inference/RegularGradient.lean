module

public import Econometrics.Inference.CanonicalGradient
public import Econometrics.Statistics.Sampling.LikelihoodTransfer
public import Mathlib.Probability.Moments.Variance

/-!
# Local shift restrictions for an influence representation

Local link between the likelihood transfer of van der Vaart (1998),
Theorem 6.6 (p. 90), and the derivative representation in §25.3, pp. 363–366.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

namespace Econometrics.Statistics

/-- Suppose the mean of the limiting influence under each likelihood tilt
is the inner product with its direction. Regularity requires a shift by the
target derivative in the *uncentered* statistic. These two descriptions
force representation. The limit on the tilted space need not be Gaussian.
Local deduction. -/
theorem represents_of_regular_shift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {D : H → ℝ} {ψ : H}
    {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)]
    {P : (n : ℕ) → Measure (T n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → T n → ℝ) (Z : Ω → ℝ)
    (hx : ∀ n, Measurable (X n)) (hz : Measurable Z) (hi : Integrable Z μ)
    (hc : (∫ w, Z w ∂μ) = 0)
    (R : H → (n : ℕ) → Measure (T n)) [∀ s n, IsProbabilityMeasure (R s n)]
    (Q : H → Measure Ω) [∀ s, IsProbabilityMeasure (Q s)]
    (L : H → (n : ℕ) → T n → ℝ) (W : H → Ω → ℝ)
    (hl : ∀ s ∈ S, ∀ n, Measurable (L s n)) (hw : ∀ s ∈ S, Measurable (W s))
    (hn : ∀ s ∈ S, ∀ n, 0 ≤ᵐ[P n] L s n) (hp : ∀ s ∈ S, 0 ≤ᵐ[μ] W s)
    (hr : ∀ s ∈ S, ∀ n, (P n).withDensity (fun w => ENNReal.ofReal (L s n w)) ≤ R s n)
    (hq : ∀ s ∈ S, μ.withDensity (fun w => ENNReal.ofReal (W s w)) = Q s)
    (hj : ∀ s ∈ S, TendstoInDistribution (fun n x => (X n x, L s n x)) atTop
      (fun w => (Z w, W s w)) P μ)
    (hmean : ∀ s ∈ S, (∫ w, Z w ∂Q s) = ⟪ψ,s⟫)
    (hreg : ∀ s ∈ S, TendstoInDistribution X atTop (fun w => Z w + D s) (R s) μ) :
    Represents S D ψ := by
  intro s hs
  have ht := tendstoInDistribution_likelihoodTransfer hx (hl s hs) hz (hw s hs)
    (hn s hs) (hp s hs) (hr s hs) (hq s hs) (hj s hs)
  have he := tendstoInDistribution_unique X ht (hreg s hs)
  have heq := congrArg (fun M : Measure ℝ => ∫ x, x ∂M) he
  change (∫ x, id x ∂(Q s).map Z) = ∫ x, id x ∂μ.map (fun w => Z w + D s) at heq
  rw [integral_map hz.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (hz.add_const (D s)).aemeasurable measurable_id.aestronglyMeasurable] at heq
  change (∫ w, Z w ∂Q s) = ∫ w, Z w + D s ∂μ at heq
  rw [hmean s hs, integral_add hi (integrable_const _), integral_const, hc,
    probReal_univ, one_smul, zero_add] at heq
  exact heq

end Econometrics.Statistics
