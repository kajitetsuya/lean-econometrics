module

public import Econometrics.Estimation.LinearGMM
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Feasible normal intervals for linear GMM coordinates -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Estimation.GMM

variable {I K Ω Ω' : Type*} [Fintype I] [Fintype K]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [Fintype K] [IsProbabilityMeasure ν] in
/-- An arbitrary row of a finite loading preserves centering. -/
theorem loaded_mean_zero (B : Matrix K I ℝ) (j : K) {S : Ω' → I → ℝ}
    (hS : HasGaussianLaw S ν) (hzero : ∀ i, (∫ ω, S ω i ∂ν) = 0) :
    (∫ ω, (B *ᵥ S ω) j ∂ν) = 0 := by
  change (∫ ω, ∑ i, B j i * S ω i ∂ν) = 0
  rw [integral_finsetSum]
  · simp [integral_const_mul, hzero]
  · intro i _
    exact (hS.eval i).integrable.const_mul _

/-- Apply the interval to a normalized coordinate with a centered Gaussian
limit. The interval is the whole line when the estimated variance is nonpositive. -/
theorem coordinate_coverage
    (fit : ℕ → Ω → K → ℝ) (β : K → ℝ) (r : ℕ → ℝ)
    (B : Matrix K I ℝ) (j : K) (S : Ω' → I → ℝ)
    (v : ℕ → Ω → ℝ) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : TendstoInDistribution (fun n ω => r n • (fit n ω - β))
      atTop (fun ω => B *ᵥ S ω) (fun _ => μ) ν)
    (hS : HasGaussianLaw S ν) (hzero : ∀ i, (∫ ω, S ω i ∂ν) = 0)
    (hv : TendstoInMeasure μ v atTop (fun _ => sandwich B (scoreCovariance ν S) j j))
    (hm : ∀ n, Measurable (v n)) (hp : 0 < sandwich B (scoreCovariance ν S) j j) :
    Tendsto (fun n => μ.real {ω | β j ∈ normalContrastInterval
      (fit n ω j) (v n ω) (r n) α}) atTop (𝓝 (1 - α)) := by
  let L (ω : Ω') := (B *ᵥ S ω) j
  let σ := Real.sqrt (sandwich B (scoreCovariance ν S) j j)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hp
  have he : σ ^ 2 = sandwich B (scoreCovariance ν S) j j := Real.sq_sqrt hp.le
  obtain ⟨hg, hc⟩ := gaussian_mulVec_hasCovariance B S hS
  have hl : HasGaussianLaw L ν := hg.eval j
  have hvar : Var[L; ν] = σ ^ 2 := by
    rw [he, ← covariance_self hl.aemeasurable]
    exact congrFun (congrFun hc j) j
  let Z (ω : Ω') := L ω / σ
  have hz : HasGaussianLaw Z ν := by
    simpa only [Z, div_eq_mul_inv, mul_comm, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using
      hl.map_fun (σ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hZ : HasLaw Z (gaussianReal 0 1) ν := by
    have hmean : (∫ ω, Z ω ∂ν) = 0 := by
      rw [show Z = fun ω => L ω / σ from rfl, integral_div,
        show (∫ ω, L ω ∂ν) = 0 from loaded_mean_zero B j hS hzero, zero_div]
    have hvar' : Var[Z; ν] = 1 := by
      unfold Z
      simp_rw [div_eq_mul_inv]
      rw [variance_mul_const, hvar, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hσ.ne')]
    refine ⟨hz.aemeasurable, ?_⟩
    rw [hz.map_eq_gaussianReal, hmean, hvar']
    simp
  have hs : TendstoInDistribution (fun n ω => r n * (fit n ω j - β j)) atTop
      (fun ω => σ * Z ω) (fun _ => μ) ν := by
    have heq : (fun ω => σ * Z ω) = L := funext fun ω => mul_div_cancel₀ _ hσ.ne'
    rw [heq]
    exact h.continuous_comp (continuous_apply j)
  exact normalContrastInterval_coverage _ v r (β j) hα₀ hα₁ hσ hr hs (by rw [he]; exact hv) hm hZ

end Econometrics.Estimation.GMM
