module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic

/-! # Finite linear filters

Covariances of centered random variables are inner products in real L². The algebra
below also applies to orthogonal sequences in a real inner product space.
-/

@[expose] public section

open scoped BigOperators Topology ProbabilityTheory RealInnerProductSpace
open Filter MeasureTheory

namespace Econometrics.Statistics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak white noise, with centered components when interpreted in L². -/
structure OrthogonalWhiteNoise (innovation : ℤ → H) (variance : ℝ) : Prop where
  inner_eq (s t : ℤ) : ⟪innovation s, innovation t⟫ = if s = t then variance else 0

theorem orthogonalWhiteNoise_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (innovation : ℤ → Ω → ℝ) (variance : ℝ) (memLp : ∀ t, MemLp (innovation t) 2 μ)
    (centered : ∀ t, (∫ ω, innovation t ω ∂μ) = 0)
    (covariance : ∀ s t, cov[innovation s, innovation t; μ] = if s = t then variance else 0) :
    OrthogonalWhiteNoise (fun t => (memLp t).toLp (innovation t)) variance := by
  constructor
  intro s t
  rw [← covariance, ProbabilityTheory.covariance, L2.inner_def, centered s, centered t]
  apply integral_congr_ae
  filter_upwards [(memLp s).coeFn_toLp, (memLp t).coeFn_toLp] with ω hs ht
  simp [hs, ht, mul_comm]

/-- Apply a finite filter with integer lag indices. -/
noncomputable def finiteLinearFilter (lags : Finset ℤ) (weight : ℤ → ℝ)
    (innovation : ℤ → H) (t : ℤ) : H :=
  ∑ j ∈ lags, weight j • innovation (t - j)

/-- Signed lags at which a finite filter can have nonzero autocovariance. -/
def filterCovarianceLags (lags : Finset ℤ) : Finset ℤ :=
  (lags ×ˢ lags).image (fun ij => ij.2 - ij.1)

/-- The lag-`h` covariance, in the convention `Cov(X_t, X_{t+h})`. -/
noncomputable def finiteFilterCovariance (lags : Finset ℤ) (weight : ℤ → ℝ)
    (variance : ℝ) (h : ℤ) : ℝ :=
  ∑ i ∈ lags, ∑ j ∈ lags, if j - i = h then weight i * weight j * variance else 0

theorem inner_finiteLinearFilter (lags : Finset ℤ) (weight : ℤ → ℝ)
    {innovation : ℤ → H} {variance : ℝ} (noise : OrthogonalWhiteNoise innovation variance)
    (t h : ℤ) :
    ⟪finiteLinearFilter lags weight innovation t,
      finiteLinearFilter lags weight innovation (t + h)⟫ =
      finiteFilterCovariance lags weight variance h := by
  simp only [finiteLinearFilter, finiteFilterCovariance, sum_inner]
  simp only [inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, noise.inner_eq]
  by_cases eq : j - i = h
  · rw [ite_eq_left eq, ite_eq_left (by omega : t - i = t + h - j)]
    ring
  · rw [ite_eq_right eq, ite_eq_right (by omega : t - i ≠ t + h - j), mul_zero, mul_zero]

theorem finiteFilterCovariance_eq_zero_of_notMem (lags : Finset ℤ) (weight : ℤ → ℝ)
    (variance : ℝ) {h : ℤ} (outside : h ∉ filterCovarianceLags lags) :
    finiteFilterCovariance lags weight variance h = 0 := by
  unfold finiteFilterCovariance
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ite_eq_right ?_
  intro heq
  exact outside (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, heq⟩)

/-- The long-run variance sums the autocovariances over all signed lags. -/
noncomputable def finiteFilterLRV (lags : Finset ℤ) (weight : ℤ → ℝ) (variance : ℝ) : ℝ :=
  ∑ h ∈ filterCovarianceLags lags, finiteFilterCovariance lags weight variance h

theorem finiteFilterLRV_eq (lags : Finset ℤ) (weight : ℤ → ℝ) (variance : ℝ) :
    finiteFilterLRV lags weight variance = variance * (∑ i ∈ lags, weight i) ^ 2 := by
  unfold finiteFilterLRV finiteFilterCovariance
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ lags, ∑ j ∈ lags, weight i * weight j * variance := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single (j - i)]
      · simp
      · intro h _ hne
        simp [Ne.symm hne]
      · intro notmem
        exact (notmem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)).elim
    _ = _ := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

/-- Exact variance of a weighted finite sum of filtered observations, for arbitrary signed
time indices and observation weights. A weighted mean uses normalized observation weights. -/
theorem inner_weighted_finiteLinearFilter (lags times : Finset ℤ) (weight obsWeight : ℤ → ℝ)
    {innovation : ℤ → H} {variance : ℝ} (noise : OrthogonalWhiteNoise innovation variance) :
    ⟪∑ t ∈ times, obsWeight t • finiteLinearFilter lags weight innovation t,
      ∑ t ∈ times, obsWeight t • finiteLinearFilter lags weight innovation t⟫ =
      ∑ s ∈ times, ∑ t ∈ times,
        obsWeight s * obsWeight t * finiteFilterCovariance lags weight variance (t - s) := by
  simp only [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hcov := inner_finiteLinearFilter lags weight noise s (t - s)
  rw [show s + (t - s) = t by omega] at hcov
  rw [hcov]
  ring

/-- Response at horizon `n` to a unit step that persists from date zero. -/
noncomputable def distributedLagStepResponse (weight : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), weight j

/-- Under absolute summability the permanent-step response converges to the sum of the
distributed-lag weights. -/
theorem tendsto_distributedLagStepResponse (weight : ℕ → ℝ)
    (absolute : Summable fun j => |weight j|) :
    Tendsto (distributedLagStepResponse weight) atTop (𝓝 (∑' j, weight j)) :=
  (absolute.of_norm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

end Econometrics.Statistics
