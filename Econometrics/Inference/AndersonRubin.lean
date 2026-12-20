module

public import Econometrics.Inference.AndersonRubinLaw
public import Econometrics.Statistics.Sampling.FDistribution
public import Econometrics.Statistics.Testing.Inversion

/-!
# Exact confidence sets by Anderson–Rubin inversion
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Econometrics.Statistics

namespace Econometrics.Inference.AndersonRubin

variable {E Included P Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [Fintype Included] [Fintype P] [MeasurableSpace Ω] {r s : ℕ}

/-- The Anderson–Rubin upper-tail rejection region at a fixed threshold. -/
def rejectionRegion (b : Design Included r s E) (c : ℝ) (outcome : Ω → E)
    (endogenous : Ω → P → E) (candidate : P → ℝ) : Set Ω :=
  {ω | c < statistic b (outcome ω) (endogenous ω) candidate}

/-- The confidence set retains joint coefficient values whose tests do not reject. -/
def confidenceSet (b : Design Included r s E) (c : ℝ) (outcome : Ω → E)
    (endogenous : Ω → P → E) (ω : Ω) : Set (P → ℝ) :=
  invertTests (rejectionRegion b c outcome endogenous) ω

private theorem measurable_statistic_under_null {ε : Ω → E}
    (b : Design Included r s E) (endogenous : Ω → P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hσ : 0 < σ) (hε : Measurable ε) :
    Measurable (fun ω => statistic b
      (structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω))
      (endogenous ω) trueCoefficient) := by
  simp_rw [statistic_eq_under_null b _ _ _ hIncluded _ hσ]
  fun_prop

variable [FiniteDimensional ℝ E]

/-- The true coefficient's rejection probability is the upper tail of the central F law. -/
theorem measureReal_rejection_under_null {μ : Measure Ω} {ε : Ω → E}
    (b : Design Included r s E) (c : ℝ) (endogenous : Ω → P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hσ : 0 < σ) (hε : Measurable ε) (law : HasLaw ε (stdGaussian E) μ) :
    μ.real (rejectionRegion b c (fun ω =>
      structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω)) endogenous trueCoefficient) =
    (centralF (r + 1) (s + 1)).real (Set.Ioi c) := by
  rw [← map_statistic_under_null b endogenous trueCoefficient includedEffect hIncluded σ hσ law]
  simp only [Measure.real, Measure.map_apply
    (measurable_statistic_under_null b endogenous trueCoefficient includedEffect hIncluded σ hσ hε)
    measurableSet_Ioi]
  rfl

/-- Any threshold with central F upper-tail probability `α` yields exact coverage.
The endogenous regressors may be arbitrary functions of the sample, including functions of
the structural error, and the exogenous design is fixed. -/
theorem measureReal_coverage_under_null {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → E}
    (b : Design Included r s E) {c α : ℝ} (critical : (centralF (r + 1) (s + 1)).real (Set.Ioi c) = α)
    (endogenous : Ω → P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hσ : 0 < σ) (hε : Measurable ε) (law : HasLaw ε (stdGaussian E) μ) :
    μ.real {ω | trueCoefficient ∈ confidenceSet b c (fun ω =>
      structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω)) endogenous ω} = 1 - α := by
  have hs : MeasurableSet (rejectionRegion b c (fun ω =>
      structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω)) endogenous trueCoefficient) :=
    (measurable_statistic_under_null b endogenous trueCoefficient includedEffect hIncluded σ hσ hε)
      measurableSet_Ioi
  unfold confidenceSet
  rw [measureReal_coverage_invertTests μ hs,
    measureReal_rejection_under_null b c endogenous trueCoefficient includedEffect hIncluded σ hσ hε law,
    critical]

/-- A calibrated Anderson–Rubin threshold exists for every interior level and gives exact
coverage for a fixed exogenous design. -/
theorem exists_exact_coverage {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → E}
    (b : Design Included r s E) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (endogenous : Ω → P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hσ : 0 < σ) (hε : Measurable ε) (law : HasLaw ε (stdGaussian E) μ) :
    ∃ c, (centralF (r + 1) (s + 1)).real (Set.Ioi c) = α ∧
      μ.real {ω | trueCoefficient ∈ confidenceSet b c (fun ω =>
        structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω)) endogenous ω} = 1 - α := by
  obtain ⟨c, critical⟩ := exists_centralF_criticalValue r s hα₀ hα₁
  exact ⟨c, critical, measureReal_coverage_under_null b critical endogenous trueCoefficient
    includedEffect hIncluded σ hσ hε law⟩

end Econometrics.Inference.AndersonRubin
