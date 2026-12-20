module

public import Econometrics.Statistics.Sampling.LinearFilterSpectrum
public import Econometrics.Statistics.Sampling.StableAR1
public import Econometrics.Statistics.Sampling.VectorAutoregression
public import Econometrics.Statistics.Sampling.LocalProjection
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic

/-! # Linear time-series examples -/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter

namespace Econometrics.Examples

open Statistics

def firstDifferenceWeight (j : ℤ) : ℝ := if j = 0 then 1 else -1

/-- The first difference has variance twice the innovation variance, and covariance
minus the innovation variance at lag one. -/
theorem firstDifferenceCovariances (variance : ℝ) :
    finiteFilterCovariance {0, 1} firstDifferenceWeight variance 0 = 2 * variance ∧
    finiteFilterCovariance {0, 1} firstDifferenceWeight variance 1 = -variance := by
  simp only [finiteFilterCovariance, Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
    Finset.sum_singleton, firstDifferenceWeight]
  norm_num
  ring

/-- First differences cancel at frequency zero, regardless of the innovation variance. -/
theorem firstDifferenceLRV (variance : ℝ) :
    finiteFilterLRV {0, 1} firstDifferenceWeight variance = 0 := by
  rw [finiteFilterLRV_eq, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [firstDifferenceWeight]

theorem firstDifferenceSpectrumZero (variance : ℝ) :
    (2 * Real.pi : ℝ) * finiteFilterSpectrum {0, 1} firstDifferenceWeight variance 0 = 0 := by
  rw [finiteFilterSpectrum_zero, firstDifferenceLRV, Complex.ofReal_zero]

/-- A geometrically decaying distributed lag with coefficient `1/2` has step multiplier 2. -/
theorem geometricStepResponse :
    Tendsto (distributedLagStepResponse (fun j => (1 / 2 : ℝ) ^ j)) atTop (𝓝 2) := by
  have stable : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have absolute : Summable fun j : ℕ => |(1 / 2 : ℝ) ^ j| := by
    simpa only [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)] using
      summable_geometric_of_norm_lt_one stable
  convert tendsto_distributedLagStepResponse _ absolute using 1
  rw [tsum_geometric_of_norm_lt_one stable]
  norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A triangular two-variable VAR with correlated, unit-variance innovations. -/
theorem correlatedVAR_two (innovation : ℕ → Fin 2 → H) (ρ : ℝ)
    (covariance : ∀ s t i j, ⟪innovation s i, innovation t j⟫ =
      if s = t then (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j else 0) :
    ⟪varForecastError (!![1, 1; 0, 1]) innovation 2 0,
      varForecastError (!![1, 1; 0, 1]) innovation 2 1⟫ = 1 + 2 * ρ := by
  rw [inner_varForecastError_two _ _ _ covariance]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp
  ring

variable [CompleteSpace H]

/-- In a stable AR(1), the known innovation is orthogonal to past outcomes, and the
population LP at horizon h recovers the impulse loading φ to the h. -/
theorem knownInnovation_AR1_localProjection {φ variance : ℝ} {innovation : ℤ → H}
    (stable : ‖φ‖ < 1) (noise : OrthogonalWhiteNoise innovation variance)
    (positive : 0 < variance) (t : ℤ) (h : ℕ) :
    ⟪innovation t, stableAR1 φ innovation (t - 1)⟫ = 0 ∧
      localProjectionCoefficient (innovation t) (stableAR1 φ innovation (t + h)) = φ ^ h := by
  constructor
  · rw [inner_innovation_stableAR1 stable noise, ite_eq_right (by omega)]
  · unfold localProjectionCoefficient
    rw [inner_innovation_stableAR1 stable noise, noise.inner_eq, ite_eq_left rfl,
      ite_eq_left (by omega : t ≤ t + (h : ℤ)), show (t + (h : ℤ) - t).toNat = h by omega,
      mul_div_cancel_right₀ _ positive.ne']

end Econometrics.Examples
