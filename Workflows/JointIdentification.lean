import Econometrics.Identification.JointResponse
import EconometricsExamples.BinaryIVBounds
import Mathlib.Tactic.NormNum

/-! Local trial specialization of MathEconLib issue #914, comment 7895816167,
using EconometricsExamples.BinaryIVBounds, lines 17–23. -/

open Econometrics.Identification Econometrics.Identification.ResponseTransport
open Econometrics.Identification.JointResponse
open Econometrics.Causal.BinaryIVBounds Econometrics.Causal.BinaryIVBounds.Examples

namespace Walkthrough.JointIdentification

private theorem valid_trial : Valid trialTable := by
  change (1 : ℝ) = 1 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧
    (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 + 0 + 1 / 2 : ℝ) = 1
  norm_num

/-- Every point of the segment is realized by a single law for the trial. -/
theorem trial_joint :
    identifiedSet Simplex observed joint trialTable =
      {x | x.1 = 1 / 2 + x.2 ∧ x.2 ∈ Set.Icc 0 (1 / 2)} :=
  joint_segment valid_trial

/-- The two marginal endpoints cannot come from the same trial law. -/
theorem trial_gap :
    1 / 2 ∈ identifiedSet Simplex observed ate trialTable ∧
    1 / 2 ∈ identifiedSet Simplex observed share trialTable ∧
    (1 / 2, 1 / 2) ∉ identifiedSet Simplex observed joint trialTable :=
  marginal_gap valid_trial (by change (0 : ℝ) < 1 / 2; norm_num)

end Walkthrough.JointIdentification
