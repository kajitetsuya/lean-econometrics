module

import Econometrics.Causal.ComplierCouplings
import Econometrics.Causal.IVResponses
import Econometrics.Causal.DistributionalWald
import Mathlib.Tactic.NormNum

/-! # Noncompliance with the same data and different individual gains -/

open scoped NNReal
open MeasureTheory Set Econometrics.Causal Econometrics.Causal.DistributionalIV
open Econometrics.Identification
noncomputable section
namespace Econometrics.Examples.Compliers

private def coin : Measure Bool := lawMix (Measure.dirac false) (Measure.dirac true) (1/2)

private instance : IsProbabilityMeasure coin := by
  constructor
  rw [coin, lawMix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel, ENNReal.ofReal_one]

private def pair (flip : Bool) : Measure (Bool × Bool) :=
  coin.map fun u => (u, if flip then !u else u)

private instance (b : Bool) : IsProbabilityMeasure (pair b) :=
  by
    unfold pair
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

private theorem marginals (b : Bool) : pair b ∈ couplings coin coin := by
  let f (u : Bool) := if b then !u else u
  have h : Measurable f := measurable_of_finite _
  constructor
  · exact (Measure.fst_map_prodMk (μ := coin) measurable_id h).trans Measure.map_id
  · refine (Measure.snd_map_prodMk (μ := coin) measurable_id h).trans ?_
    cases b
    · exact Measure.map_id
    · have he : (1 : ℝ) - 1/2 = 1/2 := by norm_num
      simp only [coin, lawMix, he, Measure.map_add _ _ h, Measure.map_smul _ h.aemeasurable,
        Measure.map_dirac]
      rw [add_comm]
      rfl

/-- A quarter never take treatment, a quarter always take it and half comply. -/
private def pop (b : Bool) : Population Bool where
  fixed d := (1/4 : ℝ≥0) • Measure.dirac d
  finite _ := by infer_instance
  share := 1/2
  nonneg := by norm_num
  total := by norm_num [measureReal_def, Measure.smul_apply]
  pair := pair b
  prob := inferInstance

private def gain (π : Measure (Bool × Bool)) := π.real {(false, true)}

private theorem gain_values : gain (pair false) = 0 ∧ gain (pair true) = 1/2 := by
  have h (b : Bool) : gain (pair b) = coin.real {u | (u, if b then !u else u) = (false,true)} :=
    map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)
  have he (s : Set Bool) : coin.real s =
      (1-1/2)*(Measure.dirac false).real s + 1/2*(Measure.dirac true).real s :=
    lawMix_real _ _ _ (by norm_num) (by norm_num)
  rw [h, h, he, he]
  norm_num [measureReal_def, Measure.dirac_apply]

/-- Positive first stage and the full observed joint table still leave
the fraction of benefiting compliers undetermined. -/
theorem gain_not_identified (e : Design) :
    ¬ PointIdentified (fun n : Population Bool => 0 < n.share) (observe e)
      (fun n => gain n.pair) (observe e (pop false)) := by
  have hc : pair true ∈ couplings (pop false).pair.fst (pop false).pair.snd := by
    change pair true ∈ couplings (pair false).fst (pair false).snd
    rw [(marginals false).1, (marginals false).2]
    exact marginals true
  have hp : 0 < (pop false).share := by change (0 : ℝ) < 1/2; norm_num
  refine not_pointIdentified_of_ne (pop false) (replacePair (pop false) (pair true) inferInstance)
    hp rfl hp (observe_replacePair e _ _ _ hc) ?_
  change gain (pair false) ≠ gain (pair true)
  norm_num [gain_values.1, gain_values.2]

/-- With no compliers the observed first stage vanishes for either placeholder. -/
private def noCompliers (b : Bool) : Population Bool where
  fixed d := if d then 0 else Measure.dirac false
  finite d := by cases d <;> simp <;> infer_instance
  share := 0
  nonneg := le_rfl
  total := by simp [measureReal_def]
  pair := Measure.dirac (b,b)
  prob := inferInstance

theorem zero_stage (e : Design) :
    firstStage e (observe e (noCompliers false)) = 0 ∧
    observe e (noCompliers false) = observe e (noCompliers true) ∧
    marginal (noCompliers false) false ≠ marginal (noCompliers true) false := by
  refine ⟨firstStage_eq e _, ?_, ?_⟩
  · funext z d
    simp [observe, cell, noCompliers]
  · intro hh
    have h := congrArg (fun ν : Measure Bool => ν {false}) hh
    simp [marginal, noCompliers, Measure.fst, Measure.map_dirac] at h

#print axioms gain_not_identified
#print axioms zero_stage
#print axioms Responses.recover_recorded
#print axioms pointIdentified_marginal
#print axioms firstStage_eq
#print axioms event_formula
#print axioms row_total
#print axioms wald_eq_mean_gain
#print axioms restricted_subset
#print axioms identifiedSet_eq_couplings

end Econometrics.Examples.Compliers
