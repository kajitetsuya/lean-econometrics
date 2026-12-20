module

public import Econometrics.Statistics.Testing.NormalInterval
import Mathlib.Tactic.Linarith

/-! # Inference from an outcome jump and a receipt jump

The population identification conditions are separate. Here the observable
jump estimates must supply a centered residual limit at the true parameter.
-/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Topology

namespace Econometrics.Inference.JumpRatio

/-- Inversion of a residual statistic allows a candidate-dependent variance.
Local derivation via normal contrast calibration. -/
noncomputable def inverted (y d : ℝ) (v : ℝ → ℝ) (r α : ℝ) : Set ℝ :=
  {t | (0:ℝ) ∈ normalContrastInterval (y-t*d) (v t) r α}

/-- A common fitted variance permits a ratio-centered interval when the
estimated first stage is positive. -/
noncomputable def interval (y d v r α : ℝ) : Set ℝ :=
  if 0 < d then inverted y d (fun _ => v) r α else univ

/-- The radius equals the normal multiplier times the residual scale
divided by the normalization and the estimated first stage. -/
theorem interval_eq {y d v r α : ℝ} (hd : 0 < d) (hv : 0 < v) (hr : 0 < r) :
    interval y d v r α =
      Icc (y/d - normalCutoff α * Real.sqrt v / r / d)
          (y/d + normalCutoff α * Real.sqrt v / r / d) := by
  ext t
  simp only [interval, ite_eq_left hd, inverted, mem_ofPred_eq, normalContrastInterval,
    ite_eq_left (And.intro hv hr), mem_Icc, ← sub_div, ← add_div, div_le_iff₀ hd, le_div_iff₀ hd]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- No lower bound on the first stage is required for inversion when the
null residual limit and its scale are valid along the sequence. This is
a statement about coverage, not identification. -/
theorem inverted_coverage (y d : ℕ → Ω → ℝ) (v : ℕ → Ω → ℝ → ℝ)
    (r : ℕ → ℝ) (θ : ℝ) {α σ : ℝ} {Z : Ω' → ℝ}
    (ha : 0 < α ∧ α < 1) (hs : 0 < σ) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hc : TendstoInDistribution (fun n ω => r n * (y n ω - θ*d n ω))
      atTop (fun z => σ * Z z) (fun _ => μ) ν)
    (hv : TendstoInMeasure μ (fun n ω => v n ω θ) atTop (fun _ => σ^2))
    (hm : ∀ n, Measurable (fun ω => v n ω θ))
    (hz : HasLaw Z (gaussianReal 0 1) ν) :
    Tendsto (fun n => μ.real {ω | θ ∈ inverted (y n ω) (d n ω) (v n ω) (r n) α})
      atTop (𝓝 (1-α)) := by
  refine normalContrastInterval_coverage (fun n ω => y n ω - θ*d n ω)
    (fun n ω => v n ω θ) r 0 ha.1 ha.2 hs hr ?_ hv hm hz
  simpa only [sub_zero] using hc

/-- At a positive limiting jump the fallback has negligible probability.
The fitted residual variance may use a consistent pilot. -/
theorem interval_coverage (y d v : ℕ → Ω → ℝ) (r : ℕ → ℝ) (θ : ℝ)
    {α σ δ : ℝ} {Z : Ω' → ℝ}
    (ha : 0 < α ∧ α < 1) (hs : 0 < σ) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hc : TendstoInDistribution (fun n ω => r n * (y n ω - θ*d n ω))
      atTop (fun z => σ * Z z) (fun _ => μ) ν)
    (hv : TendstoInMeasure μ v atTop (fun _ => σ^2)) (hm : ∀ n, Measurable (v n))
    (hz : HasLaw Z (gaussianReal 0 1) ν)
    (hp : 0 < δ) (hd : TendstoInMeasure μ d atTop (fun _ => δ)) :
    Tendsto (fun n => μ.real {ω | θ ∈ interval (y n ω) (d n ω) (v n ω) (r n) α})
      atTop (𝓝 (1-α)) := by
  have hj := inverted_coverage y d (fun n ω _ => v n ω) r θ ha hs hr hc hv hm hz
  have hb := tendsto_measureReal_nonpos_of_tendstoInMeasure hp hd
  have hu := hj.add hb
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hj hu ?_ ?_
  · intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hw
    by_cases h : 0 < d n ω
    · simpa only [mem_ofPred_eq, interval, ite_eq_left h] using hw
    · simp [interval,h]
  · intro n
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hw
    by_cases h : 0 < d n ω
    · left
      simpa only [mem_ofPred_eq, interval, ite_eq_left h] using hw
    · exact Or.inr (le_of_not_gt h)

end Econometrics.Inference.JumpRatio
