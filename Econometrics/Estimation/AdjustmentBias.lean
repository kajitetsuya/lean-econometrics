module

public import Econometrics.Causal.MeanWeighting
public import Econometrics.Estimation.PartiallyLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Population bias on a fresh observation

Freeze the training data. X may have any
measurable range. The propensity error is measured relative to the fitted
propensity. This avoids imposing a uniform lower bound on the true propensity.
-/

@[expose] public section

open MeasureTheory Econometrics.Estimation.PartiallyLinear

namespace Econometrics.Causal.MeanAdjustment

variable {Ω B D : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]
  [DecidableEq D] [MeasurableSingletonClass D] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → B} {A : Ω → D} {a : D} {y v : Ω → ℝ} {e m q r : B → ℝ}

/-- Exact signed augmented-score bias and the L² product bound under
conditional mean exchangeability. Integrability and clipping are required
only under the evaluation law. The regressions can be unbounded. -/
theorem augmented_bias (hx : Measurable X) (ha : Measurable A) (hy : Integrable y μ)
    (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) (he : Version μ X (selected A a) e)
    (hv : Version μ X v m) (hq : Measurable q) (hr : Measurable r)
    {c : ℝ} (hcq : 0 < c) (hl : ∀ᵐ x ∂μ.map X, c ≤ q x)
    (hf : MemLp (fun ω => (q (X ω) - e (X ω)) / q (X ω)) 2 μ)
    (hg : MemLp (fun ω => r (X ω) - m (X ω)) 2 μ) :
    let f := fun ω => (q (X ω) - e (X ω)) / q (X ω)
    let g := fun ω => r (X ω) - m (X ω)
    let score := r ∘ X + ipw X A (y - r ∘ X) a q
    let bias := (∫ ω, score ω ∂μ) - ∫ ω, v ω ∂μ
    bias = pairing μ f g ∧
      |bias| ≤ Real.sqrt (pairing μ f f) * Real.sqrt (pairing μ g g) := by
  intro f g score bias
  suffices h : bias = pairing μ f g by
    exact ⟨h, h.symm ▸ abs_pairing_le μ f g hf hg⟩
  let M := MeasurableSpace.comap X ‹MeasurableSpace B›
  let _ : MeasurableSpace Ω := mΩ
  have hri : Integrable (r ∘ X) μ := by
    have hmi : Integrable (m ∘ X) μ :=
      hv.2.1.comp_measurable hx
    convert (hg.integrable (by norm_num)).add hmi using 1
    ext ω
    simp
  have hnum := numerator_integrable ha a (hy.sub hri)
  have hip := ipw_integrable hx ha (hy.sub hri) a hq hcq hl
  have hcond : μ[selected A a * (y - r ∘ X) | M] =ᵐ[μ]
      fun ω => e (X ω) * (m (X ω) - r (X ω)) := by
    rw [mul_sub, mul_comm (selected A a) (r ∘ X)]
    have hint : Integrable ((r ∘ X) * selected A a) μ := by
      rw [mul_comm]
      exact numerator_integrable ha a hri
    refine (condExp_sub (numerator_integrable ha a hy) hint M).trans ?_
    have hp := condExp_mul_of_stronglyMeasurable_left
      (measurable_in_covariates X hr) hint (selected_integrable ha a)
    filter_upwards [hp, numerator_eq hx ha hi hc hm, he.condExp_eq hx (selected_integrable ha a),
      hv.condExp_eq hx hi] with ω h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, M] at *
    rw [h₂, h₁, ← h₃, ← h₄]
    ring
  have hw := condExp_mul_of_stronglyMeasurable_left
    (measurable_in_covariates X hq.inv) (g := selected A a * (y - r ∘ X)) hip hnum
  have hid : μ[score - v | M] =ᵐ[μ] f * g := by
    refine (condExp_sub (hri.add hip) hi M).trans ?_
    have hadd := condExp_add hri hip M
    filter_upwards [hadd, hw, hcond, hv.condExp_eq hx hi, ae_of_ae_map hx.aemeasurable hl]
      with ω h₁ h₂ h₃ h₄ h₅
    change μ[ipw X A (y - r ∘ X) a q | M] ω =
      (q (X ω))⁻¹ * μ[selected A a * (y - r ∘ X) | M] ω at h₂
    rw [Pi.sub_apply, h₁, Pi.add_apply, condExp_of_stronglyMeasurable hx.comap_le
      (measurable_in_covariates X hr) hri, h₂, h₃, ← h₄]
    have hn := (hcq.trans_le h₅).ne'
    simp only [Pi.mul_apply, f, g, Function.comp_apply]
    field_simp
    ring
  unfold bias
  rw [← integral_sub (show Integrable score μ from hri.add hip) hi,
    ← integral_condExp hx.comap_le (f := fun a => score a - v a)]
  exact integral_congr_ae hid

end Econometrics.Causal.MeanAdjustment
