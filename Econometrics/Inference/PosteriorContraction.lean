module

public import Econometrics.Inference.BayesUpdate
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Testing and prior mass for a posterior bound

This is a finite-experiment comparison, applicable to different experiments
at each row. No topology on the parameter space is imposed. Use measurable
bad parameter sets, e.g., complements of balls or sets outside a sieve.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Econometrics.Inference.BayesUpdate

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {prior : Measure T} [IsProbabilityMeasure prior] {P : Measure X} [IsProbabilityMeasure P]
    {L : T → X → ℝ≥0∞}

/-- Local testing inequality. For data outside D, the likelihood on N
is at least b. The numerator integrates only over nonrejections. For a measurable rejection region
and a model density relative to P, the inner integral is the type-II probability.
Measures of arbitrary data sets elsewhere are outer measures.
P is the true law and need not coincide with any member of the model. -/
theorem posterior_tail_le (hL : Measurable (Function.uncurry L))
    {B N : Set T} (hB : MeasurableSet B) (hN : MeasurableSet N)
    {reject D : Set X}
    {b ε : ℝ≥0∞} (hb : 0 < b) (hε : 0 < ε)
    (hb' : b ≠ ∞) (hε' : ε ≠ ∞) (hp : 0 < prior N)
    (lower : ∀ x ∉ D, ∀ t ∈ N, b ≤ L t x)
    (finite : ∀ x ∉ D, evidence prior L x ≠ ∞) :
    P {x | ε ≤ update prior L hL x B} ≤
      P D + P reject + (∫⁻ t in B, ∫⁻ x in rejectᶜ, L t x ∂P ∂prior) / (ε * (b * prior N)) := by
  let num := fun x => ∫⁻ t in B, L t x ∂prior
  let k := ε * (b * prior N)
  let A := {x | k ≤ num x}
  have hk : k ≠ 0 := mul_ne_zero hε.ne' (mul_ne_zero hb.ne' hp.ne')
  have hfin : k ≠ ∞ := ENNReal.mul_ne_top hε' (ENNReal.mul_ne_top hb' (measure_ne_top _ _))
  have hm : Measurable num := hL.lintegral_prod_left
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have hsub : {x | ε ≤ update prior L hL x B} ⊆ (D ∪ reject) ∪ (A ∩ rejectᶜ) := by
    intro x hx
    by_cases hd : x ∈ D
    · exact Or.inl (Or.inl hd)
    by_cases hr : x ∈ reject
    · exact Or.inl (Or.inr hr)
    refine Or.inr ⟨?_, hr⟩
    have he : b * prior N ≤ evidence prior L x := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' hN (lower x hd)).trans (setLIntegral_le_lintegral _ _)
    have he' : evidence prior L x ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero hb.ne' hp.ne')) he).ne'
    change ε ≤ update prior L hL x B at hx
    rw [update_apply, ite_eq_right (not_or.mpr ⟨he',finite x hd⟩), Measure.smul_apply,
      smul_eq_mul, withDensity_apply _ hB, mul_comm, ← div_eq_mul_inv] at hx
    exact (mul_le_mul_of_nonneg_left he hε.le).trans
      ((ENNReal.le_div_iff_mul_le (.inl he') (.inl (finite x hd))).mp hx)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) ?_))
  rw [← Measure.restrict_apply hA]
  have hmark := meas_ge_le_lintegral_div (μ := P.restrict rejectᶜ) hm.aemeasurable hk hfin
  unfold num at hmark
  rw [lintegral_lintegral_swap hL.aemeasurable]
  exact hmark

end Econometrics.Inference.BayesUpdate
