module

import Econometrics.Identification.ConditionalMoments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Conditional averaging and bridge identification

A single row with two equally likely columns identifies the bridge's integral. The two
coordinate functions taking values zero and one in opposite orders solve the same bridge
equation and have different values at the first column. Adding a third, zero-mass column
preserves the conditional average on the supported columns.
-/

open scoped BigOperators

namespace Econometrics.Identification.Examples

private noncomputable def binaryLaw : FiniteJointLaw Unit Bool where
  mass _ _ := 1 / 2
  mass_nonneg _ _ := by norm_num
  mass_sum := by norm_num [Fintype.sum_bool]

private def binaryRow : binaryLaw.ZSupport :=
  ⟨(), by norm_num [FiniteJointLaw.zMass, binaryLaw, Fintype.sum_bool]⟩

private def binaryColumn (b : Bool) : binaryLaw.WSupport :=
  ⟨b, by norm_num [FiniteJointLaw.wMass, binaryLaw]⟩

private theorem binaryAverage (h : binaryLaw.WSupport → ℝ) (z : binaryLaw.ZSupport) :
    binaryLaw.conditionalExpectation h z =
      (1 / 2 : ℝ) * h (binaryColumn true) + (1 / 2 : ℝ) * h (binaryColumn false) := by
  have hmass : binaryLaw.zMass z.val = 1 := by
    norm_num [FiniteJointLaw.zMass, binaryLaw, Fintype.sum_bool]
  have hext (b : Bool) : binaryLaw.extend h b = h (binaryColumn b) :=
    binaryLaw.extend_on_support h (binaryColumn b)
  rw [FiniteJointLaw.conditionalExpectation_apply, hmass, Fintype.sum_bool, div_one, hext, hext]
  rfl

private def bridge₁ (w : binaryLaw.WSupport) : ℝ := if w.val then 1 else 0

private def bridge₂ (w : binaryLaw.WSupport) : ℝ := if w.val then 0 else 1

private noncomputable def firstCoordinate : (binaryLaw.WSupport → ℝ) →ₗ[ℝ] ℝ where
  toFun h := h (binaryColumn true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem bridge₁_moment : binaryLaw.conditionalExpectation bridge₁ = fun _ => 1 / 2 := by
  funext z
  rw [binaryAverage]
  norm_num [bridge₁, binaryColumn]

private theorem bridge₂_moment : binaryLaw.conditionalExpectation bridge₂ = fun _ => 1 / 2 := by
  funext z
  rw [binaryAverage]
  norm_num [bridge₂, binaryColumn]

example : PointIdentified (fun _ => True) binaryLaw.conditionalExpectation id (fun _ => 1 / 2) ↔
    Function.Injective binaryLaw.conditionalExpectation :=
  binaryLaw.pointIdentified_bridge_iff_injective bridge₁_moment

example : PointIdentified (fun _ => True) binaryLaw.conditionalExpectation binaryLaw.integral
    (fun _ => 1 / 2) :=
  binaryLaw.pointIdentified_integral bridge₁_moment

example : binaryLaw.integral bridge₁ = (1 / 2 : ℝ) ∧ binaryLaw.integral bridge₁ =
    binaryLaw.integral bridge₂ := by
  refine ⟨?_, binaryLaw.integral_eq_of_conditionalExpectation_eq
    (bridge₁_moment.trans bridge₂_moment.symm)⟩
  have hext (b : Bool) : binaryLaw.extend bridge₁ b = bridge₁ (binaryColumn b) :=
    binaryLaw.extend_on_support bridge₁ (binaryColumn b)
  norm_num [Fintype.sum_bool, hext, FiniteJointLaw.wMass, binaryLaw, bridge₁, binaryColumn]

example : ¬ PointIdentified (fun _ => True) binaryLaw.conditionalExpectation firstCoordinate
    (fun _ => 1 / 2) := by
  refine not_pointIdentified_of_ne bridge₁ bridge₂ trivial bridge₁_moment trivial bridge₂_moment ?_
  norm_num [firstCoordinate, bridge₁, bridge₂, binaryColumn]

private noncomputable def augmentedLaw : FiniteJointLaw Unit (Option Bool) where
  mass _ w := match w with
    | none => 0
    | some _ => 1 / 2
  mass_nonneg _ w := by cases w <;> norm_num
  mass_sum := by norm_num [Fintype.sum_option, Fintype.sum_bool]

private def augmentedRow : augmentedLaw.ZSupport :=
  ⟨(), by norm_num [FiniteJointLaw.zMass, augmentedLaw, Fintype.sum_option, Fintype.sum_bool]⟩

private def augmentedColumn (b : Bool) : augmentedLaw.WSupport :=
  ⟨some b, by norm_num [FiniteJointLaw.wMass, augmentedLaw]⟩

example : ¬ 0 < augmentedLaw.wMass none := by
  norm_num [FiniteJointLaw.wMass, augmentedLaw]

example (h : binaryLaw.WSupport → ℝ) :
    augmentedLaw.conditionalExpectation (fun w => h (binaryColumn (w.val.getD false))) augmentedRow =
      binaryLaw.conditionalExpectation h binaryRow := by
  let hAug : augmentedLaw.WSupport → ℝ := fun w => h (binaryColumn (w.val.getD false))
  have hext (b : Bool) : augmentedLaw.extend hAug (some b) = hAug (augmentedColumn b) :=
    augmentedLaw.extend_on_support hAug (augmentedColumn b)
  have hrow : augmentedLaw.zMass augmentedRow.val = 1 := by
    norm_num [FiniteJointLaw.zMass, augmentedLaw, Fintype.sum_option, Fintype.sum_bool]
  change augmentedLaw.conditionalExpectation hAug augmentedRow = _
  rw [binaryAverage, FiniteJointLaw.conditionalExpectation_apply, hrow, div_one,
    Fintype.sum_option, Fintype.sum_bool, hext, hext]
  simp [hAug, augmentedColumn, augmentedLaw]

end Econometrics.Identification.Examples
