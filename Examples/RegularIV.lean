module

import Econometrics.Estimation.ScalarIVExample
import Econometrics.Inference.LinearIV
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Regular IV confidence intervals

The scalar example has a constant instrument and an endogenous regressor equal to two plus
a symmetric binary sign. The second client uses the regular-IV contrast theorem to cover one coordinate of a
finite-dimensional coefficient vector.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace Econometrics.Estimation.Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At the cutoff one, the feasible interval for the symmetric-sign model has limiting
coverage equal to the standard normal probability of `[-1, 1]`. -/
theorem regularIV_bernoulli_coverage (B : ℕ → Ω → Bool) (β : ℝ)
    (hindep : iIndepFun B μ) (hident : ∀ i, IdentDistrib (B i) (B 0) μ μ)
    (hB : HasLaw (B 0) (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) μ) :
    Tendsto (fun n : ℕ => μ.real {ω |
      β ∈ scalarIVConfidenceInterval (fun k ω => 2 + scalarIVSign (B k ω))
        (fun k ω => β * (2 + scalarIVSign (B k ω)) + scalarIVSign (B k ω)) n ω 1})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-1) 1))) :=
  bernoulliScalarIV_coverage B id β hindep hident hB HasLaw.id 1 zero_le_one

example (B : ℕ → Ω → Bool) (β : ℝ) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    scalarIVFit (fun k ω => 2 + scalarIVSign (B k ω))
        (fun k ω => β * (2 + scalarIVSign (B k ω)) + scalarIVSign (B k ω)) n ω =
      twoStageLeastSquares
        (Matrix.of (fun _ _ : Fin 1 =>
          scalarIVMean (fun k ω => 2 + scalarIVSign (B k ω)) n ω))
        1 (fun _ => scalarIVMean
          (fun k ω => β * (2 + scalarIVSign (B k ω)) + scalarIVSign (B k ω)) n ω) 0 := by
  apply scalarIVFit_eq_twoStageLeastSquares
  let S (k : ℕ) (ω : Ω) := scalarIVSign (B k ω)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hMean : scalarIVMean (fun k ω => 2 + S k ω) n ω = 2 + scalarIVMean S n ω := by
    unfold scalarIVMean
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  change scalarIVMean (fun k ω => 2 + S k ω) n ω ≠ 0
  rw [hMean]
  exact (scalarIVMean_regressor_pos S
    (by intro k ω; unfold S scalarIVSign; split <;> norm_num) n hn ω).ne'

variable {Ω' I K : Type*} [MeasurableSpace Ω'] [Fintype I] [Fintype K]
  [DecidableEq I] [DecidableEq K] {ν : Measure Ω'} [IsProbabilityMeasure ν]

example {Aₙ : ℕ → Ω → Matrix I K ℝ} {Gₙ : ℕ → Ω → Matrix I I ℝ} {qₙ : ℕ → Ω → I → ℝ}
    {A : Matrix I K ℝ} {G : Matrix I I ℝ} {q : I → ℝ} {β : K → ℝ}
    {S : Ω' → I → ℝ} (k : K) (se : ℕ → Ω → ℝ) (scale : ℕ → ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    (hMoments : TendstoInMeasure μ (fun n ω => (Aₙ n ω, Gₙ n ω)) atTop (fun _ => (A, G)))
    (hMomentsMeas : ∀ n, AEMeasurable (fun ω => (Aₙ n ω, Gₙ n ω)) μ)
    (hqMeas : ∀ n, AEMeasurable (qₙ n) μ)
    (hG : G.det ≠ 0) (hN : (ivNormal A G).det ≠ 0) (hValid : q = A *ᵥ β)
    (hScore : TendstoInDistribution
      (fun n ω => scale n • ((qₙ n ω - Aₙ n ω *ᵥ β) - (q - A *ᵥ β))) atTop S (fun _ => μ) ν)
    (hGaussian : HasGaussianLaw S ν)
    (hCenter : (∫ ω, (ivLoading A G *ᵥ S ω) k / σ ∂ν) = 0)
    (hVariance : Var[fun ω => (ivLoading A G *ᵥ S ω) k / σ; ν] = 1)
    (hse : TendstoInMeasure μ (fun n ω => (se n ω)⁻¹) atTop (fun _ => σ⁻¹))
    (hseMeas : ∀ n, AEMeasurable (fun ω => (se n ω)⁻¹) μ) :
    Tendsto (fun n => μ.real {ω | scale n *
      ((twoStageLeastSquares (Aₙ n ω) (Gₙ n ω) (qₙ n ω)) k - β k) / se n ω ∈ Set.Icc (-1) 1})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-1) 1))) :=
  regularIV_contrast_coverage (LinearMap.proj k) se scale hσ zero_le_one hMoments
    hMomentsMeas hqMeas hG hN hValid hScore hGaussian hCenter hVariance hse hseMeas

end Econometrics.Estimation.Examples
