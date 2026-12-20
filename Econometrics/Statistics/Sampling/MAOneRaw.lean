module

public import Econometrics.Statistics.Sampling.MAOne
public import Econometrics.Statistics.Sampling.CovarianceRange
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Moment laws for an MA(1)

Lag-zero and lag-one products are functions of overlapping innovation
triples. Fourth moments suffice for the square integrability of each product.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory NNReal ENNReal
noncomputable section
namespace Econometrics.Statistics.MAOne

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε : ℕ → Ω → ℝ} (θ b : ℝ)

/-- LLN for any square-integrable measurable function of consecutive triples. -/
theorem triple_lln (h : Innovations ε μ) (f : ℝ × ℝ × ℝ → ℝ) (hf : Measurable f)
    (Y : ℕ → Ω → ℝ) (he : ∀ i ω, Y i ω = f (ε i ω, ε (i+1) ω, ε (i+2) ω))
    (h₂ : MemLp (Y 0) 2 μ) (a : ℝ) (ha : (∫ ω, Y 0 ω ∂μ) = a) :
    TendstoInMeasure μ (scoreSampleMean Y) atTop (fun _ => a) := by
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ := by
    rw [funext (he i), funext (he 0)]
    exact (identDistrib_triplet ε h.independent h.identical i).comp hf
  have hp (i : ℕ) := (hid i).memLp_iff.mpr h₂
  have hc (i j : ℕ) (hij : i+2 < j) : cov[Y i, Y j; μ] = 0 := by
    have hind : IndepFun (Y i) (Y j) μ := by
      rw [funext (he i), funext (he j)]
      exact (indepFun_triplet ε h.independent (fun k => (h.measurable k).aemeasurable)
        i j hij).comp hf hf
    exact hind.covariance_eq_zero (hp i) (hp j)
  have havg : scoreSampleMean Y = fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω := by
    funext n ω
    rw [scoreSampleMean, div_eq_inv_mul]
  rw [havg]
  exact covarianceRange_lln Y 2 a Var[Y 0; μ] hp (fun i => (hid i).integral_eq.trans ha)
      (fun i => (hid i).variance_eq.le) hc

theorem shifted_mean_lln (h : Innovations ε μ) :
    TendstoInMeasure μ (scoreSampleMean (fun i => process θ b ε (i+1)))
      atTop (fun _ => θ) :=
  triple_lln h (fun z => θ + (z.2.2 + b*z.2.1)) (by fun_prop) _ (fun _ _ => rfl)
    (process_memLp θ b h 1) θ (process_mean θ b h 1)

theorem process_memLp_four (h : Innovations ε μ) (h₄ : MemLp (ε 0) 4 μ) (i : ℕ) :
    MemLp (process θ b ε i) 4 μ := by
  have hl (k : ℕ) := (h.identical k).memLp_iff.mpr h₄
  exact (memLp_const θ).add ((hl (i+1)).add ((hl i).const_smul b))

theorem raw_mean (h : Innovations ε μ) (k : ℕ) :
    (∫ ω, process θ b ε 0 ω * process θ b ε k ω ∂μ) =
      cov[process θ b ε 0, process θ b ε k; μ] + θ^2 := by
  rw [covariance_eq_sub (process_memLp θ b h 0) (process_memLp θ b h k),
    process_mean θ b h, process_mean θ b h]
  simp only [Pi.mul_apply]
  ring

private instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    have h : (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

theorem raw_zero_lln (h : Innovations ε μ) (h₄ : MemLp (ε 0) 4 μ) :
    TendstoInMeasure μ
      (scoreSampleMean (fun i ω => process θ b ε i ω * process θ b ε i ω))
      atTop (fun _ => (1+b^2) * Var[ε 0; μ] + θ^2) := by
  have hl := process_memLp_four θ b h h₄
  refine triple_lln h (fun z => (θ + (z.2.1 + b*z.1)) * (θ + (z.2.1 + b*z.1)))
    (by fun_prop) _ (fun _ _ => rfl) ((hl 0).mul (hl 0)) _ ?_
  exact (raw_mean θ b h 0).trans (by rw [gamma_zero θ b h])

theorem raw_one_lln (h : Innovations ε μ) (h₄ : MemLp (ε 0) 4 μ) :
    TendstoInMeasure μ
      (scoreSampleMean (fun i ω => process θ b ε i ω * process θ b ε (i+1) ω))
      atTop (fun _ => b * Var[ε 0; μ] + θ^2) := by
  have hl := process_memLp_four θ b h h₄
  refine triple_lln h (fun z => (θ + (z.2.1 + b*z.1)) * (θ + (z.2.2 + b*z.2.1)))
    (by fun_prop) _ (fun _ _ => rfl) ((hl 0).mul (hl 1)) _ ?_
  exact (raw_mean θ b h 1).trans (by rw [gamma_one θ b h 0])

end Econometrics.Statistics.MAOne
