module

public import Econometrics.Inference.AndersonRubinGeometry
public import Econometrics.Statistics.Sampling.FDistributionDefs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Gaussian null law of the Anderson–Rubin statistic
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped BigOperators RealInnerProductSpace

namespace Econometrics.Inference.AndersonRubin

variable {E Included P Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype Included] [Fintype P] [MeasurableSpace Ω] {r s : ℕ}

/-- The instrument and residual sums of squares for a transformed response. -/
noncomputable def projectedSumsOfSquares (b : Design Included r s E) (y : E) : ℝ × ℝ :=
  (blockSumSquares b instrumentIndex y, blockSumSquares b residualIndex y)

@[fun_prop]
theorem measurable_projectedSumsOfSquares [MeasurableSpace E] [BorelSpace E]
    (b : Design Included r s E) :
    Measurable (projectedSumsOfSquares b) := by
  unfold projectedSumsOfSquares blockSumSquares
  fun_prop

/-- The usual Anderson–Rubin statistic for the joint null on the endogenous coefficients. -/
noncomputable def statistic (b : Design Included r s E) (y : E) (endogenous : P → E)
    (candidate : P → ℝ) : ℝ :=
  fRatio (r + 1) (s + 1) (projectedSumsOfSquares b (transformedResponse y endogenous candidate))

private theorem projectedSumsOfSquares_eq_under_null
    (b : Design Included r s E) (endogenous : P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (ε : E) :
    projectedSumsOfSquares b (transformedResponse
      (structuralResponse endogenous trueCoefficient includedEffect σ ε) endogenous trueCoefficient) =
    Prod.map (fun x => σ ^ 2 * x) (fun x => σ ^ 2 * x) (projectedSumsOfSquares b ε) := by
  unfold projectedSumsOfSquares Prod.map
  rw [blockSumSquares_eq_under_null b instrumentIndex (by intro i j; exact Sum.inr_ne_inl)
    endogenous trueCoefficient includedEffect hIncluded σ ε,
    blockSumSquares_eq_under_null b residualIndex (by intro i j; exact Sum.inr_ne_inl)
      endogenous trueCoefficient includedEffect hIncluded σ ε]

/-- On the joint null, the statistic depends only on the standard Gaussian error.
No restriction on the endogenous regressors or how they depend on the error is needed. -/
theorem statistic_eq_under_null (b : Design Included r s E) (endogenous : P → E)
    (trueCoefficient : P → ℝ) (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hσ : 0 < σ) (ε : E) :
    statistic b (structuralResponse endogenous trueCoefficient includedEffect σ ε) endogenous trueCoefficient =
      fRatio (r + 1) (s + 1) (projectedSumsOfSquares b ε) := by
  rw [statistic, projectedSumsOfSquares_eq_under_null b endogenous trueCoefficient includedEffect hIncluded]
  simp only [fRatio, Prod.map_fst, Prod.map_snd]
  rw [mul_div_assoc (σ ^ 2) (projectedSumsOfSquares b ε).1,
    mul_div_assoc (σ ^ 2) (projectedSumsOfSquares b ε).2]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hσ.ne')

private theorem map_restrict_right_normalPi (A B : Type*) [Fintype A] [Fintype B] :
    (standardNormalPi (A ⊕ B)).map (fun (x : A ⊕ B → ℝ) (j : B) => x (.inr j)) =
      standardNormalPi B := by
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => ℝ)
  have split_law : (standardNormalPi (A ⊕ B)).map split =
      (standardNormalPi A).prod (standardNormalPi B) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ B => gaussianReal 0 1)).map_eq
  change (standardNormalPi (A ⊕ B)).map (Prod.snd ∘ split) = _
  rw [← Measure.map_map measurable_snd split.measurable, split_law]
  exact Measure.snd_prod

private theorem map_sumSquares_normalPi (a b : ℕ) :
    (standardNormalPi (Fin a ⊕ Fin b)).map (fun x =>
      (sumSquares (fun i : Fin a => x (.inl i)), sumSquares (fun j : Fin b => x (.inr j)))) =
      (centralChiSquare a).prod (centralChiSquare b) := by
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)
  have split_law : (standardNormalPi (Fin a ⊕ Fin b)).map split =
      (standardNormalPi (Fin a)).prod (standardNormalPi (Fin b)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => gaussianReal 0 1)).map_eq
  change (standardNormalPi (Fin a ⊕ Fin b)).map (Prod.map sumSquares sumSquares ∘ split) = _
  rw [← Measure.map_map (by fun_prop) split.measurable, split_law, centralChiSquare, centralChiSquare,
    Measure.map_prod_map _ _ (measurable_sumSquares _) (measurable_sumSquares _)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Standard Gaussian projections have the joint law of independent central chi-squares with
degrees of freedom given by the instrument and residual ranks. -/
theorem map_projectedSumsOfSquares_stdGaussian (b : Design Included r s E) :
    (stdGaussian E).map (projectedSumsOfSquares b) =
      (centralChiSquare (r + 1)).prod (centralChiSquare (s + 1)) := by
  let assemble (x : CoordinateIndex Included r s → ℝ) : E := ∑ i, x i • b i
  have assembleMeasurable : Measurable assemble := by unfold assemble; fun_prop
  have gaussian : stdGaussian E = (standardNormalPi (CoordinateIndex Included r s)).map assemble :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have sums : projectedSumsOfSquares b ∘ assemble = fun x =>
      (sumSquares (fun j : Fin (r + 1) => x (.inr (.inl j))),
        sumSquares (fun j : Fin (s + 1) => x (.inr (.inr j)))) := by
    funext x
    simp only [Function.comp_apply, projectedSumsOfSquares, blockSumSquares, assemble,
      b.orthonormal.inner_right_fintype, sumSquares, instrumentIndex, residualIndex]
    rfl
  rw [gaussian, Measure.map_map (measurable_projectedSumsOfSquares b) assembleMeasurable, sums]
  let twoSums (x : Fin (r + 1) ⊕ Fin (s + 1) → ℝ) :=
    (sumSquares (fun j : Fin (r + 1) => x (.inl j)), sumSquares (fun j : Fin (s + 1) => x (.inr j)))
  change (standardNormalPi (CoordinateIndex Included r s)).map
    (twoSums ∘ fun (x : CoordinateIndex Included r s → ℝ) i => x (.inr i)) = _
  rw [← Measure.map_map (by unfold twoSums; fun_prop) (by fun_prop), map_restrict_right_normalPi]
  exact map_sumSquares_normalPi _ _

private theorem map_errorSumsOfSquares {μ : Measure Ω} {ε : Ω → E}
    (b : Design Included r s E) (hε : HasLaw ε (stdGaussian E) μ) :
    μ.map (projectedSumsOfSquares b ∘ ε) =
      (centralChiSquare (r + 1)).prod (centralChiSquare (s + 1)) := by
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_projectedSumsOfSquares b).aemeasurable
    hε.aemeasurable, hε.map_eq, map_projectedSumsOfSquares_stdGaussian]

/-- Under the joint null the two projected sums have independent scaled central chi-square
laws. The product law records both marginal laws and their independence. -/
theorem map_projectedSumsOfSquares_under_null {μ : Measure Ω} {ε : Ω → E}
    (b : Design Included r s E) (endogenous : Ω → P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hε : HasLaw ε (stdGaussian E) μ) :
    μ.map (fun ω => projectedSumsOfSquares b (transformedResponse
      (structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω))
      (endogenous ω) trueCoefficient)) =
    ((centralChiSquare (r + 1)).map (fun x => σ ^ 2 * x)).prod
      ((centralChiSquare (s + 1)).map (fun x => σ ^ 2 * x)) := by
  simp_rw [projectedSumsOfSquares_eq_under_null b _ _ _ hIncluded]
  change μ.map (Prod.map (fun x => σ ^ 2 * x) (fun x => σ ^ 2 * x) ∘
    (projectedSumsOfSquares b ∘ ε)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
    ((measurable_projectedSumsOfSquares b).comp_aemeasurable hε.aemeasurable),
    map_errorSumsOfSquares b hε, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]

/-- The Anderson–Rubin statistic under the joint null has the central F law. -/
theorem map_statistic_under_null {μ : Measure Ω} {ε : Ω → E}
    (b : Design Included r s E) (endogenous : Ω → P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (hσ : 0 < σ) (hε : HasLaw ε (stdGaussian E) μ) :
    μ.map (fun ω => statistic b
      (structuralResponse (endogenous ω) trueCoefficient includedEffect σ (ε ω))
      (endogenous ω) trueCoefficient) = centralF (r + 1) (s + 1) := by
  simp_rw [statistic_eq_under_null b _ _ _ hIncluded _ hσ]
  change μ.map (fRatio (r + 1) (s + 1) ∘ (projectedSumsOfSquares b ∘ ε)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_fRatio _ _).aemeasurable
    ((measurable_projectedSumsOfSquares b).comp_aemeasurable hε.aemeasurable),
    map_errorSumsOfSquares b hε, centralF]

end Econometrics.Inference.AndersonRubin
