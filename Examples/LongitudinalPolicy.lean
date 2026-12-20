module

import Econometrics.Causal.LongitudinalPolicy
import Mathlib.Tactic.NormNum

open Econometrics.Causal.LongitudinalPolicy Econometrics.Causal.LongitudinalPolicy.Model
open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.Examples

private noncomputable def fairRule : Rule Bool Bool where
  weight _ _ _ := 1/2
  nonneg := by norm_num
  normalized := by norm_num [Fintype.sum_bool]

private noncomputable def chooseRule (choose : History Bool Bool → Bool → Bool) : Rule Bool Bool where
  weight h x a := if a = choose h x then 1 else 0
  nonneg := by intros; split <;> norm_num
  normalized := by
    intro h x
    cases hc : choose h x <;> norm_num [Fintype.sum_bool,hc]

private noncomputable def trial (assigned : Rule Bool Bool) : Model Bool Bool Bool Bool where
  mass _ := 1/2
  nonneg := by norm_num
  normalized := by norm_num [Fintype.sum_bool]
  nextCovariate u h := match h with
    | [] => u
    | (_,a)::_ => a && u
  terminal u h := match h with
    | [] => false
    | (_,a)::_ => a == u
  natural := assigned

private noncomputable def dynamic : Rule Bool Bool :=
  chooseRule (fun h x => h.isEmpty || x)

private noncomputable def static : Rule Bool Bool :=
  chooseRule (fun _ _ => true)

private def valueScore (y : Bool) : ℝ := if y then 1 else 0

private theorem dynamic_overlap : (trial fairRule).Overlap dynamic 2 := by
  norm_num [Model.Overlap,trial,fairRule]

/-- The first action affects the second covariate. Acting on that second
covariate attains one and always treating attains one half. -/
example : (trial fairRule).value dynamic valueScore 2 = 1 ∧
    (trial fairRule).value static valueScore 2 = 1/2 := by
  rw [value_eq_sumHistories, value_eq_sumHistories]
  norm_num [sumHistories, outcomeMoment, pathWeight, compatibleMass, dynamic, static,
    chooseRule, trial, valueScore, Fintype.sum_bool, Fintype.sum_prod_type]

example :
    PointIdentified (fun q : Model Bool Bool Bool Bool => q.Overlap dynamic 2)
      (fun q => q.observationAt valueScore 2) (fun q => q.value dynamic valueScore 2)
      ((trial fairRule).observationAt valueScore 2) :=
  (trial fairRule).pointIdentified_value dynamic valueScore 2 dynamic_overlap

/-- The policy's first action is impossible when natural assignment never treats. -/
example : ¬ (trial (chooseRule (fun _ _ => false))).Overlap dynamic 2 := by
  intro h
  have h0 : 0 < (trial (chooseRule (fun _ _ => false))).historyMass dynamic [] := by
    norm_num [historyMass, pathWeight, baseMass, compatibleMass, trial, Fintype.sum_bool]
  have h1 : 0 < (trial (chooseRule (fun _ _ => false))).baseNext [] true := by
    norm_num [baseNext, compatibleMass, trial, Fintype.sum_bool]
  have h2 : 0 < dynamic.weight [] true true := by norm_num [dynamic,chooseRule]
  have hf := h [] true true (by decide) h0 h1 h2
  norm_num [trial, chooseRule] at hf

end Econometrics.Causal.Examples
