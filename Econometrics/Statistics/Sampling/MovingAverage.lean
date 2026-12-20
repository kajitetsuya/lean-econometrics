module

public import Econometrics.Statistics.Sampling.Coboundary
public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A first-order moving-average score
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology ProbabilityTheory

namespace Econometrics.Statistics

variable {Ω : Type*}

/-- Average of the observed scores at indices from zero through `n - 1`. -/
noncomputable def scoreSampleMean (score : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, score k ω) / n

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- The endpoint remainder divided by the square root of sample size vanishes in probability
when the endpoints have uniformly bounded second moments. -/
theorem tendstoInMeasure_coboundary_of_uniform_eLpNorm
    (H : ℕ → Ω → ℝ) (C : ℝ≥0∞) (hC : C ≠ ∞) (bound : ∀ n, eLpNorm (H n) 2 μ ≤ C) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (H 0 ω - H n ω)) atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  simp only [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, sub_zero]
  change Tendsto (fun (n : ℕ) => eLpNorm ((Real.sqrt n)⁻¹ • (H 0 - H n)) 2 μ) atTop (𝓝 0)
  simp_rw [eLpNorm_const_smul]
  have scalarLimit : Tendsto (fun (n : ℕ) => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have normLimit : Tendsto (fun (n : ℕ) => ‖(Real.sqrt n)⁻¹‖ₑ) atTop (𝓝 0) := by
    simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal scalarLimit
  have normBound : Tendsto (fun (n : ℕ) => ‖(Real.sqrt n)⁻¹‖ₑ * (C + C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const normLimit
      (b := C + C) (Or.inr (ENNReal.add_ne_top.2 ⟨hC, hC⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds normBound (fun _ => zero_le) ?_
  intro n
  change ‖(Real.sqrt n)⁻¹‖ₑ * eLpNorm (H 0 - H n) 2 μ ≤ ‖(Real.sqrt n)⁻¹‖ₑ * (C + C)
  gcongr
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add (bound 0) (bound n))

/-- The equally weighted moving-average score from two adjacent innovations. -/
noncomputable def movingAverageScore (innovation : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  (1 / 2 : ℝ) • (innovation k + innovation (k + 1))

/-- Adjacent moving-average scores share one innovation and have covariance one quarter of the
innovation variance. -/
theorem covariance_movingAverageScore_succ [IsProbabilityMeasure μ]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (k : ℕ) :
    cov[movingAverageScore innovation k, movingAverageScore innovation (k + 1); μ] =
      Var[innovation 0; μ] / 4 := by
  have lp (i : ℕ) := (hident i).memLp_iff.mpr hLp
  have covZero {i j : ℕ} (hne : i ≠ j) :
      cov[innovation i, innovation j; μ] = 0 :=
    (hindep.indepFun hne).covariance_eq_zero (lp i) (lp j)
  unfold movingAverageScore
  rw [covariance_smul_left, covariance_smul_right, covariance_add_left (lp _) (lp _) ((lp _).add (lp _)),
    covariance_add_right (lp _) (lp _) (lp _), covariance_add_right (lp _) (lp _) (lp _),
    covZero (i := k) (j := k + 1) (by omega), covZero (i := k) (j := k + 1 + 1) (by omega),
    covZero (i := k + 1) (j := k + 1 + 1) (by omega),
    covariance_self (hident (k + 1)).aemeasurable_fst, (hident (k + 1)).variance_eq]
  ring

/-- The moving-average terminal sum has the same Gaussian limit as the innovation sum, with
variance equal to the innovation variance. -/
theorem tendstoInDistribution_movingAverageScore [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 Var[innovation 0; μ].toNNReal) ν) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, movingAverageScore innovation k ω)
      atTop Z (fun _ => μ) ν := by
  let D (k : ℕ) := innovation (k + 1)
  let H (k : ℕ) := (1 / 2 : ℝ) • innovation k
  have shiftedIdent (k : ℕ) : IdentDistrib (D k) (D 0) μ μ :=
    (hident (k + 1)).trans (hident 1).symm
  have limit :
      TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, D k ω)
        atTop Z (fun _ => μ) ν := by
    have centerD : (∫ ω, D 0 ω ∂μ) = 0 := (hident 1).integral_eq.trans centered
    have lawD : HasLaw Z (gaussianReal 0 Var[D 0; μ].toNNReal) ν := by
      simpa only [D, zero_add, (hident 1).variance_eq] using hZ
    have hLpD : MemLp (D 0) 2 μ := (hident 1).memLp_iff.mpr hLp
    have independD : iIndepFun D μ := hindep.precomp Nat.succ_injective
    simpa only [centerD, mul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_mul_sum_sub lawD hLpD independD shiftedIdent
  have endpointBound (n : ℕ) : eLpNorm (H n) 2 μ ≤ eLpNorm (H 0) 2 μ := by
    simp only [H, eLpNorm_const_smul, (hident n).eLpNorm_eq]
    exact le_rfl
  have finiteBound : eLpNorm (H 0) 2 μ ≠ ∞ := (hLp.const_smul (1 / 2 : ℝ)).eLpNorm_ne_top
  have hMeas (n : ℕ) : AEMeasurable (H n) μ :=
    ((hident n).aemeasurable_fst.const_mul (1 / 2 : ℝ))
  have decomp (k : ℕ) (ω : Ω) :
      D k ω + H k ω - H (k + 1) ω = movingAverageScore innovation k ω := by
    simp only [D, H, movingAverageScore, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  simpa only [decomp] using
    tendstoInDistribution_coboundary D H Z limit
      (tendstoInMeasure_coboundary_of_uniform_eLpNorm H _ finiteBound endpointBound)
      (fun n => ((hMeas 0).sub (hMeas n)).const_mul _)

end Econometrics.Statistics
