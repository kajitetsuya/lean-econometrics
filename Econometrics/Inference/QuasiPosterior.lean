module

public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalized exponential weights

Use Mathlib's exponential tilt for real log weights. The positive finite
normalization matters. Zero likelihoods should be handled by restricting
support or using a nonnegative density, not by applying a total real log.
-/

@[expose] public section
open MeasureTheory Real Filter

namespace Econometrics.Inference

variable {T : Type*} [MeasurableSpace T] {prior : Measure T} [IsProbabilityMeasure prior]

/-- A normalized quasi-posterior determines the log criterion up to an
additive constant prior-almost everywhere. This uses Chernozhukov and Hong (2003), §2, equation (2.1), arXiv:2301.07782, PDF p. 8. -/
theorem tilted_eq_iff_constant_difference {f g : T → ℝ}
    (hf : Integrable (fun t => exp (f t)) prior)
    (hg : Integrable (fun t => exp (g t)) prior) :
    prior.tilted f = prior.tilted g ↔ ∃ c : ℝ, ∀ᵐ t ∂prior, f t - g t = c := by
  constructor
  · intro he
    have hl := log_rnDeriv_tilted_left_self hf
    rw [he] at hl
    refine ⟨log (∫ t, exp (f t) ∂prior) - log (∫ t, exp (g t) ∂prior), ?_⟩
    filter_upwards [hl.symm.trans (log_rnDeriv_tilted_left_self hg)] with t ht
    linarith
  · rintro ⟨c,hc⟩
    have hfg : f =ᵐ[prior] g + (fun _ => c) := by
      filter_upwards [hc] with t ht
      simp only [Pi.add_apply]
      linarith
    let : IsProbabilityMeasure (prior.tilted g) := isProbabilityMeasure_tilted hg
    rw [tilted_congr hfg, ← tilted_tilted hg, tilted_const]

/-- Changing the temperature changes the law whenever the criterion is
nonconstant almost surely in the sense of not being a.e. equal to a constant.
-/
theorem temperature_injective (loss : T → ℝ)
    (h : ¬ ∃ c : ℝ, ∀ᵐ t ∂prior, loss t = c) {a b : ℝ}
    (ha : Integrable (fun t => exp (-a * loss t)) prior)
    (hb : Integrable (fun t => exp (-b * loss t)) prior)
    (he : prior.tilted (fun t => -a * loss t) = prior.tilted (fun t => -b * loss t)) :
    a = b := by
  obtain ⟨c,hc⟩ := (tilted_eq_iff_constant_difference ha hb).mp he
  by_contra hn
  apply h
  refine ⟨c / (b-a), ?_⟩
  filter_upwards [hc] with t ht
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hn))]
  rw [← ht]
  ring

end Econometrics.Inference
