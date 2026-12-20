module

public import Econometrics.Estimation.FrischWaughLovell
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The balanced-panel within transformation

Time has a nonempty finite index set. The unit dummy projection removes the sample
mean within each unit. The finite conditional model conditions on the full regressor
history and the individual effect before deriving orthogonality of the within score.
-/

@[expose] public section

open scoped BigOperators Matrix
open MeasureTheory

namespace Econometrics.Estimation.PanelWithin

variable {I T K : Type*} [Fintype T]

noncomputable def timeMean (v : T → ℝ) : ℝ :=
  (∑ t, v t) / Fintype.card T

noncomputable def within (v : T → ℝ) (t : T) : ℝ :=
  v t - timeMean v

theorem sum_within [Nonempty T] (v : T → ℝ) : (∑ t, within v t) = 0 := by
  unfold within timeMean
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

theorem within_add_const [Nonempty T] (a : ℝ) (v : T → ℝ) :
    within (fun t => a + v t) = within v := by
  funext t
  unfold within timeMean
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div]
  field_simp [hT]
  ring

theorem within_const [Nonempty T] (a : ℝ) : within (fun _ : T => a) = 0 := by
  have h := within_add_const (T := T) a (fun _ => 0)
  have hz : within (fun _ : T => 0) = 0 := by funext t; simp [within, timeMean]
  simpa only [add_zero, hz] using h

variable [Fintype I] [DecidableEq I] [DecidableEq T] [Nonempty T]

/-- Row (unit, time), column unit. -/
def unitDummies : Matrix (I × T) I ℝ :=
  Matrix.of fun row i => if row.1 = i then 1 else 0

omit [Fintype T] [DecidableEq T] [Nonempty T] in
@[simp] theorem unitDummies_mulVec (a : I → ℝ) (r : I × T) :
    ((unitDummies (T := T)) *ᵥ a) r = a r.1 := by
  simp [unitDummies, Matrix.mulVec, dotProduct]

omit [Fintype T] [DecidableEq T] in
theorem unitDummies_injective :
    Function.Injective (unitDummies (I := I) (T := T)).mulVec := by
  intro a b h
  funext i
  let t : T := Classical.choice inferInstance
  simpa only [unitDummies_mulVec] using congrFun h (i, t)

noncomputable def withinPanel (v : I × T → ℝ) (r : I × T) : ℝ :=
  within (fun s => v (r.1, s)) r.2

theorem withinPanel_eq_residualizer (v : I × T → ℝ) :
    withinPanel v = residualizer (unitDummies (I := I) (T := T)) *ᵥ v := by
  classical
  let D := unitDummies (I := I) (T := T)
  let b (i : I) := timeMean (fun t => v (i, t))
  have hr : Dᵀ *ᵥ (v - D *ᵥ b) = 0 := by
    funext j
    change (∑ r : I × T, D r j * (v r - (D *ᵥ b) r)) = 0
    rw [Fintype.sum_prod_type]
    have heq : (∑ i, ∑ t, D (i, t) j * (v (i, t) - (D *ᵥ b) (i, t))) =
        ∑ i, if i = j then ∑ t, within (fun s => v (i, s)) t else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · simp only [D, unitDummies_mulVec]
        simp [unitDummies, hi, b, within]
      · simp [D, unitDummies, hi]
    rw [heq]
    simp [sum_within]
  have hb := eq_leastSquares_of_residual_normal D v b unitDummies_injective hr
  rw [residualizer_mulVec, ← hb]
  funext r
  simp [b, withinPanel, within]

variable [Fintype K] [DecidableEq K]

noncomputable def withinDesign (X : Matrix (I × T) K ℝ) : Matrix (I × T) K ℝ :=
  Matrix.of fun r k => withinPanel (fun s => X s k) r

omit [Fintype K] [DecidableEq K] in
theorem withinDesign_eq_residualizer (X : Matrix (I × T) K ℝ) :
    withinDesign X = residualizer (unitDummies (I := I) (T := T)) * X := by
  ext r k
  exact congrFun (withinPanel_eq_residualizer (fun s => X s k)) r

/-- The identified regressor block of unit-dummy OLS equals the within coefficient. -/
theorem leastSquares_within_eq_unitDummies (X : Matrix (I × T) K ℝ) (y : I × T → ℝ)
    (hX : Function.Injective (withinDesign X).mulVec) :
    leastSquares (withinDesign X) (withinPanel y) =
      fun k => leastSquares (blockDesign (unitDummies (I := I) (T := T)) X) y (Sum.inr k) := by
  rw [withinDesign_eq_residualizer] at hX ⊢
  rw [withinPanel_eq_residualizer]
  exact (frischWaughLovell _ X y unitDummies_injective hX).symm

section StrictExogeneity

variable {H S : Type*} [Fintype H] [Fintype S]

/-- Finite history cells. Injectivity means that cells are indexed by the full regressor
path and individual effect, so no additional information is used for conditioning. -/
structure ConditionalPanel (H S T K : Type*) [Fintype H] [Fintype S] where
  mass : H → S → ℝ
  mass_nonneg : ∀ h s, 0 ≤ mass h s
  mass_sum : (∑ h, ∑ s, mass h s) = 1
  regressor : H → T → K → ℝ
  effect : H → ℝ
  history_injective : Function.Injective (fun h => (regressor h, effect h))
  error : H → S → T → ℝ

namespace ConditionalPanel

variable (p : ConditionalPanel H S T K)

def historyMass (h : H) : ℝ := ∑ s, p.mass h s

noncomputable def conditionalError (h : H) (t : T) : ℝ :=
  (∑ s, p.mass h s * p.error h s t) / p.historyMass h

/-- Every error has conditional mean zero given the whole regressor path and the
individual effect. This unnormalized form includes zero-mass histories. -/
def StrictExogenous : Prop :=
  ∀ h t, (∑ s, p.mass h s * p.error h s t) = 0

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype K] [DecidableEq K] in
theorem conditionalError_eq_zero (he : p.StrictExogenous) (h : H) (t : T) :
    p.conditionalError h t = 0 := by
  simp [conditionalError, he h t]

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype K] [DecidableEq K] in
theorem strictExogenous_of_conditionalError (he : ∀ h, 0 < p.historyMass h →
    ∀ t, p.conditionalError h t = 0) : p.StrictExogenous := by
  intro h t
  by_cases hm : 0 < p.historyMass h
  · exact (div_eq_zero_iff.mp (he h hm t)).resolve_right hm.ne'
  · have hz : p.historyMass h = 0 :=
      le_antisymm (le_of_not_gt hm) (Finset.sum_nonneg fun s _ => p.mass_nonneg h s)
    have hz' (s : S) : p.mass h s = 0 := by
      have hs : p.mass h s ≤ p.historyMass h :=
        Finset.single_le_sum (fun j _ => p.mass_nonneg h j) (Finset.mem_univ s)
      exact le_antisymm (hz ▸ hs) (p.mass_nonneg h s)
    simp [hz']

omit [DecidableEq T] [Nonempty T] [Fintype K] [DecidableEq K] in
theorem within_error_moment_by_history (he : p.StrictExogenous) (h : H) (t : T) :
    (∑ s, p.mass h s * within (p.error h s) t) = 0 := by
  have hcenter : (∑ s, p.mass h s * timeMean (p.error h s)) = 0 := by
    simp only [timeMean, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hc (j : T) : (∑ s, p.mass h s * p.error h s j) = 0 := he h j
    simp [hc]
  simp only [within, mul_sub, Finset.sum_sub_distrib, he h t, hcenter, sub_self]

omit [DecidableEq T] [Nonempty T] [Fintype K] [DecidableEq K] in
/-- Strict exogeneity implies the weighted within moment for each regressor. Weights
can depend on the full conditioning history and on the time index. -/
theorem weighted_within_moment (he : p.StrictExogenous) (w : H → T → ℝ) (k : K) :
    (∑ h, ∑ t, ∑ s, p.mass h s *
      (w h t * within (fun j => p.regressor h j k) t) * within (p.error h s) t) = 0 := by
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun t _ => ?_
  calc
    _ = (w h t * within (fun j => p.regressor h j k) t) *
        ∑ s, p.mass h s * within (p.error h s) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ = 0 := by rw [p.within_error_moment_by_history he h t, mul_zero]

end ConditionalPanel

end StrictExogeneity


section ConditionalExpectation

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {m : MeasurableSpace Ω}

omit [DecidableEq T] [Nonempty T] in
/-- Strict exogeneity with respect to the full regressor history and unit effect implies
orthogonality of every demeaned error to any integrable-product instrument measurable
with respect to that history. This also covers continuous histories. -/
theorem integral_mul_within_error_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (f : Ω → ℝ) (e : T → Ω → ℝ) (hf : AEStronglyMeasurable[m] f μ)
    (he : ∀ t, Integrable (e t) μ) (hfe : ∀ t, Integrable (f * e t) μ)
    (hStrict : ∀ t, μ[e t | m] =ᵐ[μ] 0) (t : T) :
    (∫ ω, f ω * within (fun s => e s ω) t ∂μ) = 0 := by
  have hEach (s : T) : (∫ ω, (f * e s) ω ∂μ) = 0 := by
    rw [← integral_condExp (f := f * e s) hm]
    have hz : μ[f * e s | m] =ᵐ[μ] 0 := by
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left hf (hfe s) (he s),
        hStrict s] with ω hω hzero
      simpa only [Pi.mul_apply, hzero, Pi.zero_apply, mul_zero] using hω
    rw [integral_congr_ae hz]
    simp
  have heq : (fun ω => f ω * within (fun s => e s ω) t) =
      (fun ω => (f * e t) ω - (∑ s, (f * e s) ω) / Fintype.card T) := by
    funext ω
    simp only [within, timeMean, Pi.mul_apply, mul_sub, ← mul_div_assoc, Finset.mul_sum]
  have hsum : Integrable (fun ω => (∑ s, (f * e s) ω) / Fintype.card T) μ :=
    (integrable_finsetSum _ fun s _ => hfe s).div_const _
  rw [heq, integral_sub (hfe t) hsum, hEach t, integral_div,
    integral_finsetSum _ (fun s _ => hfe s)]
  have hz (j : T) : (∫ ω, f ω * e j ω ∂μ) = 0 := hEach j
  simp [hz]

end ConditionalExpectation

end Econometrics.Estimation.PanelWithin
