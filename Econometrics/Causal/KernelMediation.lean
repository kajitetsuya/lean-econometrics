module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stochastic mediation with general mediator spaces

This generalizes the finite formula
`InterventionalMediation.Model.intervention_eq_functional`. The baseline target
measure μ, draw-arm stratum measure d and outcome-arm stratum measure o can
differ. K is the distribution of an independent mediator draw given baseline,
and Y is the conditional mean of the potential response to a fixed mediator.
Their observed versions are k and y. L is the factual mediator law in the
outcome arm. Exchangeability and consistency enter through the two conditional
version identities. The proof neither constructs conditional distributions
nor identifies natural effects.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Econometrics.Causal.KernelMediation

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]

/-- Integrate a conditional response against a stochastic intervention.
Use a probability baseline and a Markov kernel for an intervention mean.
-/
noncomputable def mean (μ : Measure X) (K : Kernel X M) (Y : X × M → ℝ) : ℝ :=
  ∫ p, Y p ∂(μ ⊗ₘ K)

variable {μ d o : Measure X} [SFinite o]
  {K k L : Kernel X M} [IsSFiniteKernel K] [IsSFiniteKernel k] [IsSFiniteKernel L]
  {Y y : X × M → ℝ}

/-- Version invariance under arm-specific baseline overlap and almost everywhere
mediator domination. A uniform likelihood-ratio bound is unnecessary.
-/
theorem mean_eq_of_versions (hd : μ ≪ d) (ho : μ ≪ o)
    (hoverlap : ∀ᵐ x ∂μ, K x ≪ L x)
    (hK : K =ᵐ[d] k) (hY : Y =ᵐ[o ⊗ₘ L] y) :
    mean μ K Y = mean μ k y := by
  unfold mean
  rw [← Measure.compProd_congr (hd.ae_eq hK)]
  exact integral_congr_ae ((ho.compProd hoverlap).ae_eq hY)

/-- Observed standardization. Integrability is required under the
intervention law, since overlap alone need not preserve integrability. -/
theorem mean_eq_standardization (hd : μ ≪ d) (ho : μ ≪ o)
    (hoverlap : ∀ᵐ x ∂μ, K x ≪ L x)
    (hK : K =ᵐ[d] k) (hY : Y =ᵐ[o ⊗ₘ L] y) (hi : Integrable Y (μ ⊗ₘ K)) :
    mean μ K Y = ∫ x, ∫ m, y (x,m) ∂(k x) ∂μ := by
  have : SFinite μ := sfinite_of_absolutelyContinuous ho
  rw [mean_eq_of_versions hd ho hoverlap hK hY]
  apply Measure.integral_compProd
  rw [← Measure.compProd_congr (hd.ae_eq hK)]
  exact hi.congr ((ho.compProd hoverlap).ae_eq hY)

end Econometrics.Causal.KernelMediation
