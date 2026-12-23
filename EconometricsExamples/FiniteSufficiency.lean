module

public import Econometrics.Statistics.Sampling.FiniteSufficiency
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

open Econometrics.Statistics.FiniteExperiment
open Econometrics.Statistics.FiniteExperiment.Model

noncomputable section

namespace Econometrics.Examples.FiniteSufficiency

/-- Two Bernoulli trials at success probabilities 0, 1/2, and 1.
The sample atoms are ordered 00, 01, 10, 11. -/
def successProbability (θ : Fin 3) : ℝ := ![0, 1 / 2, 1] θ

def successes (x : Fin 4) : Fin 3 := ![0, 1, 1, 2] x

def atomMass (θ : Fin 3) (x : Fin 4) : ℝ :=
  let p := successProbability θ
  ![(1 - p)^2, (1 - p)*p, p*(1 - p), p^2] x

def experiment : Model (Fin 3) (Fin 4) where
  mass := atomMass
  nonneg := by
    intro θ x
    fin_cases θ <;> fin_cases x <;> norm_num [atomMass, successProbability]
  total := by
    intro θ
    fin_cases θ <;> norm_num [atomMass, successProbability, Fin.sum_univ_succ]

def sharedFiber : FiberLaw experiment successes where
  kernel s x := ![![1, 0, 0, 0] x, ![0, 1 / 2, 1 / 2, 0] x, ![0, 0, 0, 1] x] s
  nonneg := by
    intro s x
    fin_cases s <;> fin_cases x <;> norm_num
  conditional := by
    intro θ s x
    fin_cases θ <;> fin_cases s <;> fin_cases x <;>
      norm_num [fiberMass, experiment, atomMass, successes, successProbability, Fin.sum_univ_succ]

theorem complete_successes : experiment.Complete successes := by
  intro g hg θ x _
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  norm_num [mean, experiment, atomMass, successes, successProbability, Fin.sum_univ_succ,
    Function.comp_apply] at h0 h1 h2
  have hm : g 1 = 0 := by linarith
  fin_cases x <;> simp [successes, h0, hm, h2]

def sampleMean (s : Fin 3) : ℝ := ![0, 1 / 2, 1] s

theorem sampleMean_unbiased : experiment.Unbiased (sampleMean ∘ successes) successProbability := by
  intro θ
  fin_cases θ <;> norm_num [mean, experiment, atomMass, sampleMean, successes,
    successProbability, Fin.sum_univ_succ, Function.comp_apply]

theorem sampleMean_umvu {u : Fin 4 → ℝ} (hu : experiment.Unbiased u successProbability)
    (θ : Fin 3) :
    experiment.variance θ (sampleMean ∘ successes) ≤ experiment.variance θ u ∧
      (experiment.variance θ (sampleMean ∘ successes) = experiment.variance θ u ↔
        experiment.Agree θ u (sampleMean ∘ successes)) :=
  sharedFiber.umvu complete_successes sampleMean_unbiased hu θ

end Econometrics.Examples.FiniteSufficiency
