module

public import Econometrics.Statistics.Sampling.FiniteLinearFilter
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! # The spectrum of a finite linear filter -/

@[expose] public section

open scoped BigOperators Topology ComplexConjugate
open MeasureTheory

namespace Econometrics.Statistics

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Angular-frequency spectral polynomial with the convention that integration over a
period uses unnormalized length measure. -/
noncomputable def finiteFilterSpectrum (lags : Finset ℤ) (weight : ℤ → ℝ) (variance : ℝ) :
    AddCircle (2 * Real.pi) → ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
    ∑ h ∈ filterCovarianceLags lags,
      (finiteFilterCovariance lags weight variance h : ℂ) • (AddCircle.fourier h : AddCircle (2 * Real.pi) → ℂ)

/-- The spectrum is the innovation variance times the squared modulus of the transfer
polynomial, scaled by the angular period. The conjugate is written explicitly. -/
theorem finiteFilterSpectrum_transfer (lags : Finset ℤ) (weight : ℤ → ℝ)
    (variance : ℝ) (x : AddCircle (2 * Real.pi)) :
    finiteFilterSpectrum lags weight variance x =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((variance : ℂ) *
        conj (∑ i ∈ lags, (weight i : ℂ) * AddCircle.fourier i x) *
          (∑ j ∈ lags, (weight j : ℂ) * AddCircle.fourier j x)) := by
  simp only [finiteFilterSpectrum, finiteFilterCovariance, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Complex.ofReal_sum, map_sum, map_mul, Complex.conj_ofReal]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single (j - i)]
  · simp only [ite_true, Complex.ofReal_mul, sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_neg]
    ring
  · intro h _ ne
    simp [Ne.symm ne]
  · intro notmem
    exact (notmem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)).elim

/-- Inversion at every signed lag. `AddCircle.fourierCoeff` uses normalized Haar measure, so
multiplication by the angular period recovers the covariance. -/
theorem fourierCoeff_finiteFilterSpectrum (lags : Finset ℤ) (weight : ℤ → ℝ)
    (variance : ℝ) (h : ℤ) :
    (2 * Real.pi : ℝ) * AddCircle.fourierCoeff (finiteFilterSpectrum lags weight variance) h =
      (finiteFilterCovariance lags weight variance h : ℂ) := by
  unfold finiteFilterSpectrum
  rw [AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply, AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier, smul_eq_mul]
    have period : (↑(2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ period, one_mul]
    by_cases mem : h ∈ filterCovarianceLags lags
    · rw [Finset.sum_eq_single h]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · exact fun hnot => (hnot mem).elim
    · rw [finiteFilterCovariance_eq_zero_of_notMem _ _ _ mem, Complex.ofReal_zero]
      exact Finset.sum_eq_zero fun j hj => by
        have hne : j ≠ h := fun heq => mem (heq ▸ hj)
        simp [Ne.symm hne]
  · intro i _
    exact (continuous_const.smul (map_continuous (AddCircle.fourier i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The spectrum at zero is the long-run variance divided by the angular period. -/
theorem finiteFilterSpectrum_zero (lags : Finset ℤ) (weight : ℤ → ℝ) (variance : ℝ) :
    (2 * Real.pi : ℝ) * finiteFilterSpectrum lags weight variance 0 =
      (finiteFilterLRV lags weight variance : ℂ) := by
  unfold finiteFilterSpectrum finiteFilterLRV
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, AddCircle.fourier_eval_zero,
    mul_one, Complex.ofReal_sum, ← mul_assoc]
  rw [mul_inv_cancel₀, one_mul]
  exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)

end Econometrics.Statistics
