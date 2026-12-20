module

import Econometrics.Causal.FuzzyRegressionDiscontinuity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Econometrics.Causal.RegressionDiscontinuity Econometrics.Identification
open Filter Set
open scoped BigOperators Topology

namespace Econometrics.Causal.Examples

private theorem twoSided_univ (mean : ℝ → ℝ) :
    (Regression.record univ mean).TwoSided 0 := by
  constructor
  · change NeBot (𝓝[univ ∩ Iio (0 : ℝ)] 0)
    rw [univ_inter]
    infer_instance
  · change NeBot (𝓝[univ ∩ Ioi (0 : ℝ)] 0)
    rw [univ_inter]
    infer_instance

private def sharp : SharpModel where
  support := univ
  untreatedMean x := x
  treatedMean x := 2 * x + 3

private theorem sharp_admissible : sharp.Admissible 0 := by
  refine ⟨twoSided_univ _, ?_, ?_⟩
  · exact continuousAt_id
  · change ContinuousAt (fun x : ℝ => 2 * x + 3) 0
    exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt

/-- Distinct slopes on the two sides give a jump of three at zero. -/
example : (SharpModel.observed 0 sharp).Jump 0 3 := by
  simpa [SharpModel.effect, sharp] using SharpModel.observed_jump 0 sharp sharp_admissible

example : PointIdentified (SharpModel.Admissible 0) (SharpModel.observed 0)
    (SharpModel.effect 0) (SharpModel.observed 0 sharp) :=
  SharpModel.pointIdentified_effect 0 sharp sharp_admissible

private def leftOnly (effect : ℝ) : SharpModel where
  support := Iio 0
  untreatedMean _ := 0
  treatedMean _ := effect

private theorem leftOnly_same (b b' : ℝ) :
    SharpModel.observed 0 (leftOnly b) = SharpModel.observed 0 (leftOnly b') := by
  classical
  unfold SharpModel.observed Regression.record
  congr 1
  ext x
  by_cases h : x < 0
  · simp [leftOnly, h, not_le_of_gt h]
  · simp [leftOnly, h]

/-- With observations only below the cutoff, even continuous potential means
can give different effects for the same recorded regression. -/
example : ¬ PointIdentified (fun m : SharpModel =>
    ContinuousAt m.untreatedMean 0 ∧ ContinuousAt m.treatedMean 0)
    (SharpModel.observed 0) (SharpModel.effect 0) (SharpModel.observed 0 (leftOnly 1)) := by
  refine not_pointIdentified_of_ne (leftOnly 1) (leftOnly 2)
    ⟨continuousAt_const,continuousAt_const⟩ rfl
    ⟨continuousAt_const,continuousAt_const⟩ (leftOnly_same 2 1) ?_
  norm_num [SharpModel.effect,leftOnly]

private noncomputable def fuzzy : FuzzyModel (Fin 3) where
  support := univ
  mass _ u := if u = 1 then 1/2 else 1/4
  nonneg := by intros; split <;> norm_num
  normalized := by intro; norm_num [Fin.sum_univ_succ]
  receipt u z := decide (u = 2) || (decide (u = 1) && z)
  outcome u received := if received then (if u = 1 then 6 else 1) else 0

private theorem fuzzy_admissible : FuzzyModel.Admissible 0 fuzzy where
  support := twoSided_univ _
  outcomeContinuous := by intro b; apply continuousAt_const
  receiptContinuous := by intro b; apply continuousAt_const
  monotone := by
    intro u
    fin_cases u <;> decide
  firstStage := by norm_num [FuzzyModel.receiptMean,fuzzy,Fin.sum_univ_succ]

/-- The receipt jump is one half. The outcome jump is three, giving the
complier mean effect of six. -/
example :
    (FuzzyModel.observed 0 fuzzy).1.Jump 0 3 ∧
    (FuzzyModel.observed 0 fuzzy).2.Jump 0 (1/2) ∧
    FuzzyModel.WaldJump (FuzzyModel.observed 0 fuzzy) 0 6 := by
  have hy := FuzzyModel.observed_outcomeJump 0 fuzzy fuzzy_admissible.outcomeContinuous
  have hd := FuzzyModel.observed_receiptJump 0 fuzzy fuzzy_admissible.receiptContinuous
  have hy' : fuzzy.outcomeMean true 0 - fuzzy.outcomeMean false 0 = 3 := by
    norm_num [FuzzyModel.outcomeMean,fuzzy,Fin.sum_univ_succ]
  have hd' : fuzzy.receiptMean true 0 - fuzzy.receiptMean false 0 = 1/2 := by
    norm_num [FuzzyModel.receiptMean,fuzzy,Fin.sum_univ_succ]
  rw [hy'] at hy
  rw [hd'] at hd
  exact ⟨hy,hd,3,1/2,hy,hd,by norm_num,by norm_num⟩

example : PointIdentified (FuzzyModel.Admissible (U := Fin 3) 0)
    (FuzzyModel.observed 0) (FuzzyModel.complierMean 0) (FuzzyModel.observed 0 fuzzy) :=
  FuzzyModel.pointIdentified_complierMean 0 fuzzy fuzzy_admissible

private noncomputable def zeroStage : FuzzyModel (Fin 3) := { fuzzy with receipt := fun _ _ => false }

/-- A positive first stage cannot be supplied by the convention for division by zero. -/
example (effect : ℝ) : ¬ FuzzyModel.WaldJump (FuzzyModel.observed 0 zeroStage) 0 effect := by
  apply FuzzyModel.not_waldJump_of_zeroReceipt (twoSided_univ _)
  have h := FuzzyModel.observed_receiptJump 0 zeroStage (fun _ => continuousAt_const)
  simpa [FuzzyModel.receiptMean,zeroStage] using h

end Econometrics.Causal.Examples
