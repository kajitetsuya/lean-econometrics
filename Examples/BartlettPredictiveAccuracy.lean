module

import Econometrics.Statistics.Testing.PredictiveAccuracy
import Mathlib.Data.Nat.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Forecast comparison with serially correlated losses -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

namespace Econometrics.Statistics.Examples

private noncomputable def forecastLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 4)

private instance : IsProbabilityMeasure forecastLaw := by
  unfold forecastLaw
  infer_instance

private def forecastInnovation (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

private theorem innovationLaw (k : ℕ) :
    IdentDistrib (forecastInnovation k) id forecastLaw (gaussianReal 0 4) := by
  refine ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 4) k).map_eq

private def windowLength (n : ℕ) : ℕ := n.sqrt.sqrt

private theorem tendsto_windowLength : Tendsto windowLength atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop ((m * m) * (m * m))] with n hn
  change m ≤ n.sqrt.sqrt
  exact Nat.le_sqrt.2 (Nat.le_sqrt.2 hn)

private theorem windowLength_rate :
    Tendsto (fun n => (windowLength n : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n => (windowLength n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_windowLength)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
    (Eventually.of_forall fun _ => by positivity)
  filter_upwards [(tendsto_atTop.1 tendsto_windowLength) 1] with n hn
  have hk : 0 < (windowLength n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (windowLength n : ℝ)^2 ≤ Real.sqrt n := by
    apply (show (windowLength n : ℝ)^2 ≤ (n.sqrt : ℝ) by
      exact_mod_cast Nat.sqrt_le' n.sqrt).trans
    exact (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast Nat.sqrt_le' n)
  have hr : 0 < Real.sqrt (n : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < (windowLength n : ℝ)^2) hq
  rw [← one_div, div_le_div_iff₀ hr hk, one_mul, ← pow_two]
  exact hq

/-- For the fixed forecasts zero and one, both have equal expected squared loss.
Their loss difference has adjacent covariance one. With a growing Bartlett window,
the signed loss comparison rejects asymptotically at the standard normal mass
outside `[-1, 1]`. -/
example :
    let first := constantForecastSquaredLoss (movingAverageForecastOutcome forecastInnovation) 0
    let second := constantForecastSquaredLoss (movingAverageForecastOutcome forecastInnovation) 1
    let D := lossDifferential first second
    EqualExpectedLoss forecastLaw first second ∧
      (∀ k, cov[D k, D (k + 1); forecastLaw] = 1) ∧
      Tendsto (fun n => forecastLaw.real (predictiveAccuracyReject first second
        (fun k => bartlettLRV D k (windowLength k)) 1 n)) atTop
        (𝓝 (1 - (gaussianReal 0 1).real (Set.Icc (-1) 1))) := by
  have hIndep : iIndepFun forecastInnovation forecastLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 4)
      (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hident (k : ℕ) : IdentDistrib (forecastInnovation k) (forecastInnovation 0) forecastLaw forecastLaw :=
    (innovationLaw k).trans (innovationLaw 0).symm
  have hLp : MemLp (forecastInnovation 0) 4 forecastLaw :=
    (innovationLaw 0).memLp_iff.mpr (memLp_id_gaussianReal 4)
  have hMean : (∫ ω, forecastInnovation 0 ω ∂forecastLaw) = 0 :=
    (innovationLaw 0).integral_eq.trans integral_id_gaussianReal
  have hVar : Var[forecastInnovation 0; forecastLaw] = 4 :=
    (innovationLaw 0).variance_eq.trans (by rw [variance_id_gaussianReal]; norm_num)
  dsimp only
  refine ⟨equalExpectedLoss_movingAverageForecast forecastInnovation hident
    (hLp.mono_exponent (by norm_num)) hMean, ?_, ?_⟩
  · intro k
    rw [lossDifferential_movingAverageForecast,
      covariance_movingAverageScore_succ forecastInnovation hIndep hident
        (hLp.mono_exponent (by norm_num)), hVar]
    norm_num
  · exact tendsto_predictiveAccuracyReject_bartlettMovingAverage forecastInnovation hIndep
      hident hLp hMean (by rw [hVar]; norm_num) windowLength tendsto_windowLength
      windowLength_rate ⟨by norm_num, rfl⟩

end Econometrics.Statistics.Examples
