import Econometrics.Estimation.NoisyLearners
import Econometrics.Causal.NoisyAdjustment
import Mathlib.Tactic.NormNum

/-! Both fits are recomputed on the opposite parity. -/
open Econometrics.NoisyAdjustment Econometrics.Estimation.ScoreRecovery
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Walkthrough.LearnedAdjustment
noncomputable section

theorem grid : OnGrid design := by
  intro x
  cases x <;> norm_num [design]

def higher (_ : Bool) : ℝ := 3/4

theorem higher_grid : OnGrid higher := by intro x; exact Or.inr rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (obs : ℕ → Ω → Obs) (ho : ∀ i, Measurable (obs i)) (hi : iIndepFun obs μ)

omit [MeasurableSpace Ω] in
/-- For each realized training fold apply the product bound with the learner's deterministic overlap. -/
theorem training_bias {p m : Bool → ℝ} (hp : Valid p) (hm : Valid m) (n : ℕ) (ω : Ω) (b : Bool)
    {u v : ℝ} (hu : ∀ x, |fit obs n ω b true x - m x| ≤ u)
    (hv : ∀ x, |fit obs n ω b false x - p x| ≤ v) :
    |(∫ z, score (fit obs n ω b false) (fit obs n ω b true) z ∂law hp hm) - target m|
      ≤ u * v / (1/4) := by
  apply bias_bound hp hm _ _ (by norm_num) _ hu hv
  intro x
  unfold fit classify
  split <;> norm_num

include ho hi in
theorem baseline_coverage (hl : ∀ i, HasLaw (obs i) (law design_valid design_valid) μ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | (1/2:ℝ) ∈ scoreConfidenceSet (learned obs) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  simpa only [show target design = 1/2 by norm_num [target,design]] using
    coverage design_valid design_valid obs ho hi hl grid grid c hc

include ho hi in
theorem changed_coverage (hl : ∀ i, HasLaw (obs i) (law design_valid higher_grid.valid) μ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | (3/4:ℝ) ∈ scoreConfidenceSet (learned obs) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  simpa only [show target higher = 3/4 by norm_num [target,higher]] using
    coverage design_valid higher_grid.valid obs ho hi hl grid higher_grid c hc

end
end Walkthrough.LearnedAdjustment
