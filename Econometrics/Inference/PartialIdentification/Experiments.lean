module

public import Econometrics.Inference.PartialIdentification.Interval
public import Econometrics.Statistics.Testing.UniformCoverage
import Mathlib.Tactic.Linarith

/-! # Sampling assumptions for interval inference

The law index can encode the sampling design. The two errors point inwards,
so large positive errors are the two sources of noncoverage.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics
noncomputable section

/-- One sampling row for a scalar identified interval. -/
structure IMRow where
  Ω : Type*
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  l : Ω → ℝ
  u : Ω → ℝ
  s : Ω → ℝ
  t : Ω → ℝ
  ml : Measurable l
  mu : Measurable u
  ms : Measurable s
  mt : Measurable t

attribute [instance] IMRow.space IMRow.prob

namespace IMRow

def error (D : IMRow) (r w : ℝ) (ω : D.Ω) := r * (D.u ω - D.l ω - w)

def coverage (D : IMRow) (r α θ : ℝ) :=
  D.μ.real {ω | θ ∈ imInterval (D.l ω) (D.u ω) (D.s ω) (D.t ω) r α}

/-- Marginal consequences of uniform joint asymptotic normality.
Positive finite population standard deviations are bounded uniformly. -/
structure Regular {P : Type*} (D : ℕ → P → IMRow) (r : ℕ → ℝ)
    (L U S T : P → ℝ) : Prop where
  rate : Tendsto r atTop atTop
  bounds : ∃ m M : ℝ, 0 < m ∧ ∀ p, S p ∈ Icc m M ∧ T p ∈ Icc m M
  ordered : ∀ p, L p ≤ U p
  left : ∀ z ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p,
    |(D n p).μ.real {ω | r n * ((D n p).l ω - L p) ≤ z * S p} - normalCDF z| < ε
  right : ∀ z ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p,
    |(D n p).μ.real {ω | r n * (U p - (D n p).u ω) ≤ z * T p} - normalCDF z| < ε
  scales : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n in atTop, ∀ p,
    (D n p).μ.real {ω | ¬ (|(D n p).s ω - S p| < ε ∧ |(D n p).t ω - T p| < ε)} < δ

/-- Stoye's local width requirement, in uniform row form.
It remains meaningful when no law at a given row has sufficiently small width. -/
def LocalWidth {P : Type*} (D : ℕ → P → IMRow) (r : ℕ → ℝ) (w : P → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
    Tendsto (fun n => r n * a n) atTop atTop ∧
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n in atTop, ∀ p, w p ≤ a n →
      (D n p).μ.real {ω | ε < |(D n p).error (r n) (w p) ω|} < δ

end IMRow
end
end Econometrics.Statistics
