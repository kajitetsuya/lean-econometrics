module

import Econometrics.Inference.AdaptiveTwoArm
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A realized adaptive two-arm experiment

Independent coins flip the previous assignment with probability one quarter.
The filtration records the randomizers already drawn. The constructed assignment
process supplies the conditional law used by the feasible interval theorem.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Econometrics.Statistics.AdaptiveTwoArm.Examples

private abbrev Sample := ℕ → Bool

private noncomputable def quarter : Set.Icc (0 : ℝ) 1 := ⟨1/4, by constructor <;> norm_num⟩

private noncomputable def coin : Measure Bool := bernoulliMeasure true false quarter

private instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

private noncomputable def experimentLaw : Measure Sample :=
  Measure.infinitePi (fun _ : ℕ => coin)

private instance : IsProbabilityMeasure experimentLaw := by unfold experimentLaw; infer_instance

private def encode (b : Bool) : ℝ := if b then 1 else 0

private def fresh (k : ℕ) (w : Sample) : ℝ := encode (w k)

private theorem fresh_binary (k : ℕ) (w : Sample) : fresh k w = 0 ∨ fresh k w = 1 := by
  cases h : w k <;> simp [fresh,encode,h]

private theorem fresh_measurable (k : ℕ) : Measurable (fresh k) :=
  (measurable_of_finite encode).comp (measurable_pi_apply k)

private theorem fresh_strong (k : ℕ) : StronglyMeasurable (fresh k) :=
  (fresh_measurable k).stronglyMeasurable

private theorem fresh_indep : iIndepFun fresh experimentLaw := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => encode)
    (fun _ => measurable_of_finite encode)

private theorem fresh_mean (k : ℕ) : (∫ w, fresh k w ∂experimentLaw) = 1/4 := by
  have hp : MeasurePreserving (fun w : Sample => w k) experimentLaw coin :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => coin) k
  have h := integral_map (μ := experimentLaw) hp.measurable.aemeasurable
    (measurable_of_finite encode).aestronglyMeasurable
  rw [hp.map_eq] at h
  change _ = ∫ w, fresh k w ∂experimentLaw at h
  rw [← h, coin, integral_bernoulliMeasure]
  norm_num [encode,quarter]

private abbrev history : Filtration ℕ (inferInstance : MeasurableSpace Sample) :=
  Filtration.natural fresh fresh_strong

private theorem fresh_condMean {k n : ℕ} (h : k < n) :
    experimentLaw[fresh n | history k] =ᵐ[experimentLaw] fun _ => 1/4 :=
  (fresh_indep.condExp_natural_ae_eq_of_lt fresh_strong h).trans
    (Eventually.of_forall fun _ => fresh_mean n)

/-- At each step a fresh coin flips the previous assignment. The coin at
index zero is an independent part of the initial history. -/
private noncomputable def assignment : ℕ → Sample → ℝ
  | 0 => fresh 1
  | k + 1 => fun w => assignment k w + (1 - 2 * assignment k w) * fresh (k + 2) w

private theorem assignment_binary (k : ℕ) (w : Sample) :
    assignment k w = 0 ∨ assignment k w = 1 := by
  induction k with
  | zero => exact fresh_binary 1 w
  | succ k ih =>
      rcases ih with hprev | hprev <;> rcases fresh_binary (k + 2) w with hnext | hnext <;>
        norm_num [assignment,hprev,hnext]

private theorem assignment_adapted (k : ℕ) :
    StronglyMeasurable[history (k + 1)] (assignment k) := by
  induction k with
  | zero => exact (Filtration.stronglyAdapted_natural fresh_strong) 1
  | succ k ih =>
      have hprev := ih.mono (history.mono (Nat.le_succ (k + 1)))
      have hnext := (Filtration.stronglyAdapted_natural fresh_strong) (k + 2)
      exact hprev.add (((stronglyMeasurable_const.sub
        (stronglyMeasurable_const.mul hprev))).mul hnext)

private theorem assignment_integrable (k : ℕ) : Integrable (assignment k) experimentLaw := by
  refine (integrable_const (1 : ℝ)).mono'
    ((assignment_adapted k).mono (history.le (k + 1))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun w => by
    rcases assignment_binary k w with hz | hz <;> simp [hz]

/-- The conditional assignment probability is one quarter after control
and three quarters after treatment. -/
private theorem assignment_condLaw (k : ℕ) :
    experimentLaw[assignment k | history k] =ᵐ[experimentLaw] switchPropensity assignment k := by
  cases k with
  | zero => exact fresh_condMean (show 0 < 1 by decide)
  | succ k =>
      let g (w : Sample) := 1 - 2 * assignment k w
      have hg : StronglyMeasurable[history (k + 1)] g :=
        stronglyMeasurable_const.sub (stronglyMeasurable_const.mul (assignment_adapted k))
      have hf : Integrable (fresh (k + 2)) experimentLaw := by
        refine (integrable_const (1 : ℝ)).mono' (fresh_strong _).aestronglyMeasurable ?_
        exact Eventually.of_forall fun w => by
          rcases fresh_binary (k + 2) w with hz | hz <;> simp [hz]
      have hp : Integrable (g * fresh (k + 2)) experimentLaw := by
        refine (integrable_const (1 : ℝ)).mono'
          (((hg.mono (history.le (k + 1))).mul (fresh_strong _)).aestronglyMeasurable) ?_
        exact Eventually.of_forall fun w => by
          rcases assignment_binary k w with ha | ha <;>
            rcases fresh_binary (k + 2) w with hf | hf <;>
              norm_num [Pi.mul_apply,g,ha,hf,Real.norm_eq_abs]
      change experimentLaw[assignment k + g * fresh (k + 2) | history (k + 1)] =ᵐ[experimentLaw] _
      refine (condExp_add (assignment_integrable k) hp _).trans ?_
      rw [condExp_of_stronglyMeasurable (history.le (k + 1)) (assignment_adapted k)
        (assignment_integrable k)]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hp hf,
        fresh_condMean (Nat.lt_succ_self (k + 1))] with w h₁ h₂
      simp only [Pi.add_apply, h₁, Pi.mul_apply, h₂, g, switchPropensity]
      ring

private noncomputable def realizedDesign : Design experimentLaw :=
  switchDesign history assignment assignment_adapted assignment_binary assignment_condLaw

/-- Time-one propensities take both values on the canonical sample space. -/
example :
    realizedDesign.propensity 1 (fun _ => false) = 1/4 ∧
    realizedDesign.propensity 1 (fun _ => true) = 3/4 := by
  norm_num [realizedDesign,switchDesign,switchPropensity,assignment,fresh,encode]

/-- The higher propensity is reached with probability one quarter at time one. -/
example : experimentLaw.real {w | realizedDesign.propensity 1 w = 3/4} = 1/4 := by
  have he : {w | realizedDesign.propensity 1 w = 3/4} = (fun w : Sample => w 1) ⁻¹' {true} := by
    ext w
    cases h : w 1 <;> norm_num [realizedDesign,switchDesign,switchPropensity,assignment,fresh,encode,h]
  have hp : MeasurePreserving (fun w : Sample => w 1) experimentLaw coin :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => coin) 1
  rw [he, measureReal_def, ← Measure.map_apply hp.measurable (measurableSet_singleton _), hp.map_eq]
  change coin.real {true} = _
  rw [coin, bernoulliMeasure_real_apply_of_mem_of_notMem quarter (measurableSet_singleton _)
    (by simp) (by simp)]
  rfl

/-- Asymptotic coverage is derived under the constructed sequential assignment law. -/
example (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => experimentLaw.real {w | (2 : ℝ) ∈ realizedDesign.feasibleInterval c n w})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  apply realizedDesign.feasibleInterval_coverage _ c hc
  exact switchPropensity_values assignment_binary

end Econometrics.Statistics.AdaptiveTwoArm.Examples
