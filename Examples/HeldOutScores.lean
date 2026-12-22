module

import Econometrics.Statistics.Sampling.HeldOutTransport
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A held-out fold from one i.i.d. sequence

At size `n + 1`, the first block supplies a training sign and the next block supplies
the evaluation signs. The learned score uses the first training draw, scaled by the
inverse block size. The two blocks are disjoint subsets of the same i.i.d. sample.
-/

open Econometrics.Statistics.HeldOut MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

namespace Econometrics.Examples.HeldOutScores

private def signValue (x : Bool) : ℝ := if x then 1 else -1

private noncomputable def scale (n : ℕ) : ℝ := (↑(n + 1) : ℝ)⁻¹

private noncomputable def fittedScore (n : ℕ) (train : Fin (n + 1) → Bool) (x : Bool) : ℝ :=
  scale n * signValue (train 0) * signValue x

private noncomputable def fairBool : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

local instance : IsProbabilityMeasure fairBool := by unfold fairBool; infer_instance

private theorem disjointBlocks (n : ℕ) :
    Function.Injective (Sum.elim (fun i : Fin (n + 1) => i.val)
      (fun j : Fin (n + 1) => n + 1 + j.val)) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j =>
      change i.val = n + 1 + j.val at h
      exact ((lt_of_lt_of_le i.isLt (Nat.le_add_right _ j.val)).ne h).elim
  | inr i =>
    cases j with
    | inl j =>
      change n + 1 + i.val = j.val at h
      exact ((lt_of_lt_of_le j.isLt (Nat.le_add_right _ i.val)).ne h.symm).elim
    | inr j =>
      change n + 1 + i.val = n + 1 + j.val at h
      exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

private theorem fittedScore_memLp (n : ℕ) (train : Fin (n + 1) → Bool) :
    MemLp (fittedScore n train) 2 fairBool := by
  have hp : 0 ≤ scale n := by unfold scale; positivity
  refine memLp_of_bounded (a := -scale n) (b := scale n) (Filter.Eventually.of_forall fun x => ?_)
    (measurable_of_finite (fittedScore n train)).aestronglyMeasurable 2
  change -scale n ≤ fittedScore n train x ∧ fittedScore n train x ≤ scale n
  cases ht : train 0 <;> cases x <;>
    simp [fittedScore, signValue, ht, neg_le_self hp]

private theorem fittedScore_variance (n : ℕ) (train : Fin (n + 1) → Bool) :
    Var[fittedScore n train; fairBool] ≤ scale n ^ 2 := by
  have heq (x : Bool) : fittedScore n train x ^ 2 = scale n ^ 2 := by
    cases ht : train 0 <;> cases x <;> simp [fittedScore, signValue, ht]
  calc
    _ ≤ ∫ x, fittedScore n train x ^ 2 ∂fairBool :=
      variance_le_expectation_sq (fittedScore_memLp n train).aestronglyMeasurable
    _ = _ := by simp only [heq, integral_const, probReal_univ, one_smul]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sample : ℕ → Ω → Bool) (hIndep : iIndepFun sample μ)
    (hLaw : ∀ i, HasLaw (sample i) fairBool μ) :
    TendstoInMeasure μ (fun n ω =>
      centeredSum fairBool (fittedScore n) (n + 1)
        (fun i => sample i.val ω) (fun i => sample (n + 1 + i.val) ω))
      atTop (fun _ => 0) := by
  have hscale : Tendsto scale atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply tendstoInMeasure_centeredSum_of_jointLaw fairBool
    (fun n => Measure.pi (fun _ : Fin (n + 1) => fairBool))
    (fun n => n + 1) (fun n => Nat.succ_ne_zero n)
    (fun n ω i => sample i.val ω) (fun n ω i => sample (n + 1 + i.val) ω)
    (fun n => hasLaw_training_evaluation_of_iid fairBool sample hIndep hLaw _ _ (disjointBlocks n))
    fittedScore fittedScore_memLp (fun _ => measurable_of_finite _)
    (fun n _ => scale n ^ 2) (fun _ => measurable_const) fittedScore_variance
  refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) ?_
  exact Filter.Eventually.of_forall fun _ => by simpa only [zero_pow (by decide : 2 ≠ 0)] using hscale.pow 2

end Econometrics.Examples.HeldOutScores
