module

public import Econometrics.Identification.LinearMoments
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite conditional moments

The conditional-mean operator acts on functions of the positive-mass column support and
returns functions of the positive-mass row support. Its kernel determines which features of
a compatible structural function are identified.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Identification

/-- A finite joint probability law specified by its cell masses. -/
structure FiniteJointLaw (Z W : Type*) [Fintype Z] [Fintype W] where
  /-- Joint mass of a row and column. -/
  mass : Z → W → ℝ
  mass_nonneg : ∀ z w, 0 ≤ mass z w
  mass_sum : (∑ z, ∑ w, mass z w) = 1

namespace FiniteJointLaw

variable {Z W : Type*} [Fintype Z] [Fintype W]

/-- Marginal mass of a row. -/
def zMass (law : FiniteJointLaw Z W) (z : Z) : ℝ :=
  ∑ w, law.mass z w

/-- Marginal mass of a column. -/
def wMass (law : FiniteJointLaw Z W) (w : W) : ℝ :=
  ∑ z, law.mass z w

/-- Rows where the conditional expectation is defined. -/
def ZSupport (law : FiniteJointLaw Z W) :=
  {z // 0 < law.zMass z}

/-- Columns on which the bridge is defined. -/
def WSupport (law : FiniteJointLaw Z W) :=
  {w // 0 < law.wMass w}

/-- Extend a bridge by zero off the positive-mass support. -/
noncomputable def extend (law : FiniteJointLaw Z W) (h : law.WSupport → ℝ) (w : W) : ℝ := by
  classical
  exact if hw : 0 < law.wMass w then h ⟨w, hw⟩ else 0

@[simp]
theorem extend_of_pos (law : FiniteJointLaw Z W) (h : law.WSupport → ℝ) {w : W}
    (hw : 0 < law.wMass w) : law.extend h w = h ⟨w, hw⟩ := by
  simp [extend, hw]

@[simp]
theorem extend_of_not_pos (law : FiniteJointLaw Z W) (h : law.WSupport → ℝ) {w : W}
    (hw : ¬ 0 < law.wMass w) : law.extend h w = 0 := by
  simp [extend, hw]

@[simp]
theorem extend_on_support (law : FiniteJointLaw Z W) (h : law.WSupport → ℝ)
    (w : law.WSupport) : law.extend h w.val = h w :=
  law.extend_of_pos h w.property

theorem mass_eq_zero_of_not_pos_zMass (law : FiniteJointLaw Z W) {z : Z}
    (hz : ¬ 0 < law.zMass z) (w : W) : law.mass z w = 0 := by
  classical
  have hle : law.mass z w ≤ law.zMass z :=
    Finset.single_le_sum (fun u _ => law.mass_nonneg z u) (Finset.mem_univ w)
  exact le_antisymm (hle.trans (le_of_not_gt hz)) (law.mass_nonneg z w)

theorem mass_eq_zero_of_not_pos_wMass (law : FiniteJointLaw Z W) {w : W}
    (hw : ¬ 0 < law.wMass w) (z : Z) : law.mass z w = 0 := by
  classical
  have hle : law.mass z w ≤ law.wMass w :=
    Finset.single_le_sum (fun u _ => law.mass_nonneg u w) (Finset.mem_univ z)
  exact le_antisymm (hle.trans (le_of_not_gt hw)) (law.mass_nonneg z w)

@[simp]
theorem extend_add (law : FiniteJointLaw Z W) (h₁ h₂ : law.WSupport → ℝ) (w : W) :
    law.extend (h₁ + h₂) w = law.extend h₁ w + law.extend h₂ w := by
  by_cases hw : 0 < law.wMass w
  · simp only [law.extend_of_pos _ hw]
    rfl
  · simp [hw]

@[simp]
theorem extend_smul (law : FiniteJointLaw Z W) (r : ℝ) (h : law.WSupport → ℝ) (w : W) :
    law.extend (r • h) w = r * law.extend h w := by
  by_cases hw : 0 < law.wMass w
  · simp only [law.extend_of_pos _ hw]
    rfl
  · simp [hw]

/-- Conditional expectation under the law, with each supported row normalized by its mass. -/
noncomputable def conditionalExpectation (law : FiniteJointLaw Z W) :
    (law.WSupport → ℝ) →ₗ[ℝ] (law.ZSupport → ℝ) where
  toFun h z := (∑ w, law.mass z.val w * law.extend h w) / law.zMass z.val
  map_add' h₁ h₂ := by
    funext z
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r h := by
    funext z
    simp only [extend_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mul_left_comm _ r _, ← Finset.mul_sum, mul_div_assoc]

@[simp]
theorem conditionalExpectation_apply (law : FiniteJointLaw Z W) (h : law.WSupport → ℝ)
    (z : law.ZSupport) :
    law.conditionalExpectation h z = (∑ w, law.mass z.val w * law.extend h w) / law.zMass z.val :=
  rfl

/-- Integral of a supported bridge against the marginal law of the column. -/
noncomputable def integral (law : FiniteJointLaw Z W) : (law.WSupport → ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∑ w, law.wMass w * law.extend h w
  map_add' h₁ h₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r h := by
    simp only [extend_smul, RingHom.id_apply, smul_eq_mul]
    simp only [mul_left_comm _ r _, ← Finset.mul_sum]

@[simp]
theorem integral_apply (law : FiniteJointLaw Z W) (h : law.WSupport → ℝ) :
    law.integral h = ∑ w, law.wMass w * law.extend h w :=
  rfl

/-- Any two bridges with the same conditional mean have the same marginal integral. -/
theorem integral_eq_of_conditionalExpectation_eq (law : FiniteJointLaw Z W)
    {h₁ h₂ : law.WSupport → ℝ}
    (heq : law.conditionalExpectation h₁ = law.conditionalExpectation h₂) :
    law.integral h₁ = law.integral h₂ := by
  have reorder (h : law.WSupport → ℝ) :
      law.integral h = ∑ z, ∑ w, law.mass z w * law.extend h w := by
    simp only [integral_apply, wMass, Finset.sum_mul]
    exact Finset.sum_comm
  rw [reorder, reorder]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : 0 < law.zMass z
  · have hrow := congrFun heq (⟨z, hz⟩ : law.ZSupport)
    change (∑ w, law.mass z w * law.extend h₁ w) / law.zMass z =
      (∑ w, law.mass z w * law.extend h₂ w) / law.zMass z at hrow
    exact (div_left_inj₀ hz.ne').mp hrow
  · simp [law.mass_eq_zero_of_not_pos_zMass hz]

/-- Given a compatible bridge, a linear target is identified exactly when it annihilates
the conditional moment kernel. The target may use weights from a different law. -/
theorem pointIdentified_linearTarget_iff (law : FiniteJointLaw Z W)
    (L : (law.WSupport → ℝ) →ₗ[ℝ] ℝ)
    {g : law.ZSupport → ℝ} {h₀ : law.WSupport → ℝ}
    (hCompatible : law.conditionalExpectation h₀ = g) :
    PointIdentified (fun _ => True) law.conditionalExpectation L g ↔
      law.conditionalExpectation.ker ≤ L.ker :=
  pointIdentified_linearMap_iff_ker_le _ L hCompatible

/-- A solvable conditional moment equation identifies the entire supported structural
function exactly when the operator is injective. -/
theorem pointIdentified_bridge_iff_injective (law : FiniteJointLaw Z W)
    {g : law.ZSupport → ℝ} {h₀ : law.WSupport → ℝ}
    (hCompatible : law.conditionalExpectation h₀ = g) :
    PointIdentified (fun _ => True) law.conditionalExpectation id g ↔
      Function.Injective law.conditionalExpectation := by
  rw [pointIdentified_coefficient_iff_ker_eq_bot _ hCompatible, LinearMap.ker_eq_bot]

/-- The bridge's column-marginal integral is identified at every compatible moment equation. -/
theorem pointIdentified_integral (law : FiniteJointLaw Z W)
    {g : law.ZSupport → ℝ} {h₀ : law.WSupport → ℝ}
    (hCompatible : law.conditionalExpectation h₀ = g) :
    PointIdentified (fun _ => True) law.conditionalExpectation law.integral g := by
  refine pointIdentified_of_constant h₀ trivial hCompatible (t := law.integral h₀) ?_
  intro h _ hh
  exact law.integral_eq_of_conditionalExpectation_eq (hh.trans hCompatible.symm)

end FiniteJointLaw

end Econometrics.Identification
