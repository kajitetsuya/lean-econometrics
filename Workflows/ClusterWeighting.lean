import Econometrics.Estimation.NoisyClusters
import Mathlib.Tactic

/-! The cluster-level law is the same in both intervals.
The two marginal coverage statements do not give simultaneous coverage. -/

open MeasureTheory ProbabilityTheory Filter Econometrics.NoisyAdjustment
open Econometrics.Estimation.ScoreRecovery
open scoped Topology ProbabilityTheory
namespace Walkthrough.ClusterWeighting

theorem grid : OnGrid design := by intro x; cases x <;> simp [design]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (obs : ℕ → Ω → Obs) (hobs : ∀ k, Measurable (obs k)) (hi : iIndepFun obs μ)
  (hl : ∀ k, HasLaw (obs k) (law design_valid design_valid) μ)

omit [IsProbabilityMeasure μ] in
include hobs hi in
theorem cluster_split (n : ℕ) (b : Bool) :
    IndepFun (fun ω => fit obs n ω b) (fun ω j => obs (index (!b) j) ω) μ :=
  fold_independent obs hobs hi n b

include hobs hi hl in
theorem two_intervals (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | 1/2 ∈ scoreConfidenceSet (learned obs) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) ∧
    Tendsto (fun n => μ.real {ω | 7/12 ∈ scoreConfidenceSet (Clusters.fitted obs) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  have h := coverage design_valid design_valid obs hobs hi hl grid grid c hc
  have g := Clusters.individual_coverage design_valid design_valid obs hobs hi hl grid grid c hc
  rw [Clusters.distinct_targets.1] at h
  rw [Clusters.distinct_targets.2.1] at g
  exact ⟨h,g⟩

end Walkthrough.ClusterWeighting
