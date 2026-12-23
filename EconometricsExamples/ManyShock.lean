module

import Econometrics.Estimation.ManyShock
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # A triangular shift-share design with unequal exposure -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory Topology

namespace Econometrics.Estimation.ShiftShareIV.Examples

noncomputable def weight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (if i = 0 then 2 else 1) / (n + 2)

theorem weight_nonneg (n : ℕ) (i : Fin (n + 1)) : 0 ≤ weight n i := by
  unfold weight
  split <;> positivity

theorem weight_sum (n : ℕ) : ∑ i, weight n i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [weight, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

noncomputable def design (n : ℕ) : Design (Fin (n + 1)) (Fin (n + 1)) where
  weight := weight n
  weight_nonneg := weight_nonneg n
  weight_sum := weight_sum n
  share i j := if i = j then 1 else 0
  share_nonneg i j := by split <;> norm_num
  share_sum i := by simp

theorem design_instrument (n : ℕ) (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (design n).instrument g i = g i := by
  unfold Design.instrument
  simp [design, ite_mul]

theorem design_shockMass (n : ℕ) (j : Fin (n + 1)) : (design n).shockMass j = weight n j := by
  unfold Design.shockMass
  simp [design, mul_ite]

theorem weight_sq_sum_le (n : ℕ) : (∑ j, weight n j ^ 2) ≤ 2 / ((n : ℝ) + 2) := by
  have hw (j : Fin (n + 1)) : weight n j ≤ 2 / ((n : ℝ) + 2) := by
    unfold weight
    split
    · rfl
    · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  calc
    _ ≤ ∑ j, (2 / ((n : ℝ) + 2)) * weight n j :=
      Finset.sum_le_sum fun j _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hw j) (weight_nonneg n j)
    _ = _ := by rw [← Finset.mul_sum, weight_sum, mul_one]

theorem weight_dispersion : Tendsto (fun n => ∑ j, weight n j ^ 2) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have htop := (tendsto_inv_atTop_zero.comp hd).const_mul 2
  rw [mul_zero] at htop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [div_eq_mul_inv, Function.comp_apply] using htop) (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    weight_sq_sum_le

section FairShocks

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- With diagonal shares and treatment equal to the unit's shock, the first-stage equals
one in every sample. The outcome adds a unit residual of one, and the IV coefficient is
consistent as the weighted exposure dispersion falls. -/
theorem unequalWeight_consistency (g : ℕ → Ω → ℝ) (hg : ∀ j, Measurable (g j))
    (hi : iIndepFun g μ) (hz : ∀ j, (∫ ω, g j ω ∂μ) = 0)
    (hsq : ∀ j ω, g j ω ^ 2 = 1) (β : ℝ) :
    TendstoInMeasure μ (fun n ω =>
      (design n).unitMoment (fun j => g j.val ω) (fun i => β * g i.val ω + 1) /
      (design n).unitMoment (fun j => g j.val ω) (fun i => g i.val ω))
      atTop (fun _ => β) := by
  have hLp (j : ℕ) : MemLp (g j) 2 μ :=
    (memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable).mpr
      (by simp only [hsq]; exact integrable_const _)
  have hfirst (n : ℕ) (ω : Ω) :
      (design n).unitMoment (fun j => g j.val ω) (fun i => g i.val ω) = 1 := by
    unfold Design.unitMoment
    simp only [design_instrument]
    simpa only [mul_assoc, ← pow_two, hsq, mul_one] using (design n).weight_sum
  refine unitMomentIV_tendstoInMeasure (fun n _ => design n) (fun _ j => g j.val)
    (fun _ ω i => g i.val ω) (fun _ ω i => β * g i.val ω + 1) (fun _ _ _ => 1)
    (fun _ => ⊥) (fun _ => bot_le) (r := 1) (by norm_num) (fun _ _ _ => rfl)
    (by
      simp_rw [hfirst]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds)) (fun _ j => hLp j.val)
    ?_ 1 ?_ (fun n j _ => weight n j) ?_ (fun _ _ => stronglyMeasurable_const)
    (fun n j => (hLp j.val).const_mul (weight n j)) (fun _ _ => memLp_const _) ?_
  · intro n j k hjk
    rw [condExp_bot]
    exact Eventually.of_forall fun _ => by
      change (∫ ω, (g j.val * g k.val) ω ∂μ) = 0
      rw [(hi.indepFun (fun h => hjk (Fin.ext h))).integral_mul_eq_mul_integral
        (hg _).aestronglyMeasurable (hg _).aestronglyMeasurable, hz, zero_mul]
  · intro n j
    rw [condExp_bot]
    exact Eventually.of_forall fun _ => by simp [hsq]
  · intro n j ω
    rw [(design n).shockMass_mul_average]
    simp [design, mul_ite]
  · simpa using weight_dispersion

end FairShocks

/-- Concentrating all mass on index zero leaves dispersion exactly one in every row. -/
theorem concentrated_weight_dispersion (n : ℕ) :
    (∑ j : Fin (n + 1), (if j = 0 then (1 : ℝ) else 0) ^ 2) = 1 := by
  rw [Fin.sum_univ_succ]
  simp

end Econometrics.Estimation.ShiftShareIV.Examples


