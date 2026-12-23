module

import Econometrics.Statistics.Testing.MAOneInterval
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An unequal-weight moving average and the zero-sum boundary -/

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open Econometrics.Statistics.MAOne
open scoped Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Examples.MAOne

abbrev Sample := ℕ → ℝ
def law : Measure Sample := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
local instance : IsProbabilityMeasure law := by unfold law; infer_instance

def draw (i : ℕ) (ω : Sample) := ω i

theorem draw_law (i : ℕ) : HasLaw (draw i) (gaussianReal 0 1) law :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

theorem innovations : Innovations draw law := by
  refine ⟨fun i => measurable_pi_apply i, ?_, ?_, (draw_law 0).memLp (memLp_id_gaussianReal 2),
    (draw_law 0).integral_eq.trans integral_id_gaussianReal⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  · intro i
    exact ⟨(draw_law i).aemeasurable, (draw_law 0).aemeasurable,
      (draw_law i).map_eq.trans (draw_law 0).map_eq.symm⟩

theorem unit_var : Var[draw 0; law] = 1 := by
  rw [(draw_law 0).variance_eq, variance_id_gaussianReal]
  norm_num

theorem fourth : MemLp (draw 0) 4 law := (draw_law 0).memLp (memLp_id_gaussianReal 4)

variable (θ : ℝ)

def X := process θ (1/2) draw

theorem moments (i : ℕ) :
    cov[X θ i, X θ i; law] = 5/4 ∧ cov[X θ i, X θ (i+1); law] = 1/2 ∧
      lrv (1/2) Var[draw 0; law] = 9/4 := by
  unfold X
  rw [gamma_zero θ _ innovations, gamma_one θ _ innovations, unit_var]
  norm_num [lrv]

theorem consistency :
    TendstoInMeasure law (scoreSampleMean (X θ)) atTop (fun _ => θ) :=
  mean_lln θ _ innovations

theorem clt :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (scoreSampleMean (X θ) n ω - θ))
      atTop (fun z : ℝ => (3/2)*z) (fun _ => law) (gaussianReal 0 1) := by
  have hz : HasLaw id (gaussianReal 0 Var[draw 0; law].toNNReal) (gaussianReal 0 1) := by
    rw [unit_var, Real.toNNReal_one]
    exact HasLaw.id
  have h := signed_mean_clt θ (1/2) innovations hz
  rw [show (1 + 1/2 : ℝ) = 3/2 by norm_num] at h
  exact h

theorem lrv_consistency :
    TendstoInMeasure law (estimatedLRV (X θ)) atTop (fun _ => 9/4) := by
  have h := estimatedLRV_consistent θ (1/2) innovations fourth
  rw [(moments θ 0).2.2] at h
  exact h

theorem coverage95 :
    Tendsto (fun n => law.real {ω | θ ∈ interval (X θ) (1/20) n ω})
      atTop (𝓝 (19/20)) := by
  rw [show (19/20 : ℝ) = 1 - 1/20 by norm_num]
  exact coverage θ (1/2) innovations fourth (by norm_num)
    (by rw [unit_var]; norm_num) (by norm_num) (by norm_num)

/-- The differenced sample telescopes even at finite n. -/
theorem zero_sum (n : ℕ) (ω : Sample) :
    (∑ i ∈ Finset.range n, (process θ (-1) draw i ω - θ)) = draw n ω - draw 0 ω ∧
      lrv (-1) Var[draw 0; law] = 0 := by
  rw [endpoint]
  norm_num [lrv]

#print axioms moments
#print axioms consistency
#print axioms clt
#print axioms lrv_consistency
#print axioms coverage95
#print axioms zero_sum
#print axioms prefix_congr
#print axioms interval_of_zero
#print axioms zero_estimate_negligible
#print axioms measurable_membership

end Econometrics.Examples.MAOne
