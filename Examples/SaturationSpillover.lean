module

import Econometrics.Causal.Randomization.SaturationSpillover
import Mathlib.Tactic.NormNum

open MeasureTheory Econometrics.Causal
open Econometrics.Causal.Saturation
open scoped BigOperators ENNReal

namespace Econometrics.Causal.Examples

private abbrev Units (g : Bool) := Fin (if g then 4 else 3)

private def strategyDesign : CompleteDesign Bool := ⟨1, by decide, by decide⟩

private noncomputable def saturation : Saturation.Design Bool Bool Units where
  strategyLaw := strategyDesign.law
  strategy_probability := inferInstance
  treatedCount _ s := if s then 2 else 1
  count_le := by intro g s; cases g <;> cases s <;> decide

private theorem strategy_marginal (g s : Bool) :
    saturation.strategyLaw {a | a g = s} = (1 : ℝ≥0∞) / 2 := by
  change strategyDesign.law (exposureEvent (fun z i => z i) s g) = (1 : ℝ≥0∞) / 2
  cases s
  · rw [CompleteDesign.law_exposureEvent_false]
    simp [CompleteDesign.controlCount, strategyDesign]
  · rw [CompleteDesign.law_exposureEvent_true]
    simp [strategyDesign]

/-- One of the two groups is assigned the higher strategy. Given the low
strategy, an untreated unit in the group of three has inclusion probability
one half times two thirds. -/
example : saturation.law (Saturation.Design.untreatedExposure false false (0 : Units false)) =
    ((1 : ℝ≥0∞) / 2) * ((2 : ℝ≥0∞) / 3) := by
  rw [saturation.law_untreatedExposure, strategy_marginal]
  rfl

private noncomputable def fullSaturation : Saturation.Design Bool Bool Units where
  strategyLaw := saturation.strategyLaw
  strategy_probability := inferInstance
  treatedCount g _ := Fintype.card (Units g)
  count_le := fun _ _ => le_rfl

example : fullSaturation.law
    (Saturation.Design.untreatedExposure true true (0 : Units true)) = 0 :=
  fullSaturation.law_untreatedExposure_full true true 0 rfl

private theorem saturation_overlap (s : Bool) : saturation.UntreatedOverlap s := by
  refine ⟨by decide, fun g => ⟨?_, ?_⟩⟩
  · rw [strategy_marginal]
    exact ENNReal.div_pos one_ne_zero (by simp)
  · cases g <;> cases s <;> decide

private def slope (g : Bool) : ℝ := if g then 3 else 1

private noncomputable def response : Saturation.Design.Responses Units :=
  fun g _ z => slope g * ((Finset.univ.filter fun j => z j = true).card : ℝ)

private theorem response_untreated (g s : Bool) (i : Units g) :
    saturation.untreatedMean response s g i = slope g * saturation.treatedCount g s := by
  unfold Saturation.Design.untreatedMean
  let μ := withinLaw (V := Units g) (saturation.treatedCount g s)
  let s₀ : Set (Units g → Bool) := {z | z i = false}
  have hS : MeasurableSet s₀ := (Set.toFinite _).measurableSet
  have hpos : μ s₀ ≠ 0 := by
    change withinLaw (saturation.treatedCount g s) {z : Units g → Bool | z i = false} ≠ 0
    rw [withinLaw_untreated _ (saturation.count_le g s) i]
    have hcard : (0 : ℝ≥0∞) <
        ↑(Fintype.card (Units g) - saturation.treatedCount g s) := by
      exact_mod_cast Nat.sub_pos_of_lt ((saturation_overlap s).2 g).2
    exact (ENNReal.div_pos hcard.ne' (ENNReal.natCast_ne_top _)).ne'
  have hconst : ∀ᵐ z ∂μ, z ∈ s₀ → response g i z = slope g * saturation.treatedCount g s := by
    filter_upwards [ae_treatedCount (saturation.treatedCount g s) (saturation.count_le g s)]
    with z hz _
    simp [response, hz]
  change (⨍ z in s₀, response g i z ∂μ) = _
  rw [setAverage_congr_fun hS hconst, setAverage_const hpos (measure_ne_top _ _) _]

private theorem saturation_contrast : saturation.indirectEffect response false true = 2 := by
  unfold Saturation.Design.indirectEffect Saturation.Design.strategyMean
  simp_rw [response_untreated, Fintype.sum_bool]
  norm_num [slope, saturation, Units]

private noncomputable def unitWeightedMean (s : Bool) : ℝ :=
  (∑ g : Bool, ∑ i : Units g, saturation.untreatedMean response s g i) /
    (∑ g : Bool, (Fintype.card (Units g) : ℝ))

/-- The group-average spillover is two and is estimated without design bias.
The two groups have respective spillovers one and three and sizes three and four.
Weighting by unit counts would give fifteen sevenths. -/
example : (∫ a, saturation.indirectEstimate response false true a ∂saturation.law) = 2 ∧
    unitWeightedMean true - unitWeightedMean false = 15/7 := by
  constructor
  · rw [saturation.integral_indirectEstimate response (saturation_overlap false)
      (saturation_overlap true), saturation_contrast]
  · unfold unitWeightedMean
    simp_rw [response_untreated, Fintype.sum_bool]
    norm_num [slope, saturation, Units]

end Econometrics.Causal.Examples
