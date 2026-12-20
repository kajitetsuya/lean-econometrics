module

import Econometrics.Statistics.Testing.FeasibleMovingAverage
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Feasible coverage with innovation variance four
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

namespace Econometrics.Statistics.Examples

private noncomputable def varianceFourLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 4)

private instance : IsProbabilityMeasure varianceFourLaw := by
  unfold varianceFourLaw
  infer_instance

private def innovationFour (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

private theorem innovationFour_law (k : ℕ) :
    IdentDistrib (innovationFour k) id varianceFourLaw (gaussianReal 0 4) := by
  refine ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 4) k).map_eq

/-- Independent innovations with variance four give the same standard normal cutoff
probability. The interval is computed from the observed moving-average scores. -/
example (θ : ℝ) :
    Tendsto (fun n => varianceFourLaw.real {ω |
      θ ∈ feasibleMovingAverageInterval (fun k ω => θ + movingAverageScore innovationFour k ω) 1 n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-1) 1))) := by
  have independent : iIndepFun innovationFour varianceFourLaw := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 4)
      (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have ident (k : ℕ) : IdentDistrib (innovationFour k) (innovationFour 0) varianceFourLaw varianceFourLaw :=
    (innovationFour_law k).trans (innovationFour_law 0).symm
  have lp : MemLp (innovationFour 0) 2 varianceFourLaw :=
    (innovationFour_law 0).memLp_iff.mpr (memLp_id_gaussianReal 2)
  have centered : (∫ ω, innovationFour 0 ω ∂varianceFourLaw) = 0 :=
    (innovationFour_law 0).integral_eq.trans integral_id_gaussianReal
  have variance : Var[innovationFour 0; varianceFourLaw] = 4 :=
    (innovationFour_law 0).variance_eq.trans (by rw [variance_id_gaussianReal]; norm_num)
  exact tendsto_coverage_feasibleMovingAverageInterval innovationFour independent ident lp centered
    (by rw [variance]; norm_num) θ 1 (by norm_num)

/-- At one observation the variance estimate is zero and the interval is the observed singleton. -/
example {Ω : Type*} (score : ℕ → Ω → ℝ) (ω : Ω) :
    feasibleMovingAverageInterval score 1 1 ω = {score 0 ω} := by
  norm_num [feasibleMovingAverageInterval, movingAverageLRV, scoreSampleMean]

end Econometrics.Statistics.Examples
