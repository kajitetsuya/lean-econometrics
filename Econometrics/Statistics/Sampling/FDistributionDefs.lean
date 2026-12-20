module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Central chi-square and F distributions
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Econometrics.Statistics

/-- The product law of finitely many independent standard normal coordinates. -/
noncomputable def standardNormalPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (standardNormalPi ι) := by
  unfold standardNormalPi
  infer_instance

/-- Sum of squared coordinates. -/
noncomputable def sumSquares {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

@[fun_prop]
theorem measurable_sumSquares (ι : Type*) [Fintype ι] : Measurable (sumSquares (ι := ι)) := by
  unfold sumSquares
  fun_prop

/-- The distribution of the sum of squares of `d` independent standard normal coordinates. -/
noncomputable def centralChiSquare (d : ℕ) : Measure ℝ :=
  (standardNormalPi (Fin d)).map sumSquares

instance (d : ℕ) : IsProbabilityMeasure (centralChiSquare d) := by
  unfold centralChiSquare
  infer_instance

/-- The ratio of the numerator and denominator sums of squares, each divided by its degrees
of freedom. -/
noncomputable def fRatio (r s : ℕ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / r) / (p.2 / s)

@[fun_prop]
theorem measurable_fRatio (r s : ℕ) : Measurable (fRatio r s) := by
  unfold fRatio
  fun_prop

/-- Independent central chi-square variables, divided by their degrees of freedom and
taken in ratio. The law is used at positive `r` and `s`. -/
noncomputable def centralF (r s : ℕ) : Measure ℝ :=
  ((centralChiSquare r).prod (centralChiSquare s)).map (fRatio r s)

instance (r s : ℕ) : IsProbabilityMeasure (centralF r s) := by
  unfold centralF
  infer_instance

end Econometrics.Statistics
