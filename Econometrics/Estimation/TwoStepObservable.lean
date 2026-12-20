module

public import Econometrics.Estimation.TwoStepWeightsSample
public import Econometrics.Statistics.Testing.NormalInterval

/-!
# Feasible two-step GMM as a function of observed data

Each operation is defined on arbitrary observable streams. Equality of the
first n observations implies equality of the fit, covariance and interval,
including on singular samples and at n = 0.
-/

@[expose] public section

open Econometrics.Statistics
open scoped Matrix

noncomputable section
namespace Econometrics.Estimation.TwoStepSample

variable (z : ℕ → Fin 2 → ℝ) (d y : ℕ → ℝ) (n : ℕ)

/-- Sample instrument-regressor matrix. -/
def observedA : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, z k i * d k

/-- Sample instrument-outcome vector. -/
def observedQ : Fin 2 → ℝ :=
  fun i => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, z k i * y k

/-- Identity-weighted pilot. -/
def observedPreliminary : Fin 1 → ℝ :=
  GMM.linearEstimate (observedA z d n) 1 (observedQ z y n)

/-- Second moment of the scores evaluated at the pilot. -/
def observedV : Matrix (Fin 2) (Fin 2) ℝ :=
  observedResidualCov z d y (observedPreliminary z d y n 0) n

/-- Two-step coefficient with inverse estimated covariance weight. -/
def observedFit : Fin 1 → ℝ :=
  GMM.linearEstimate (observedA z d n) (observedV z d y n)⁻¹ (observedQ z y n)

/-- Estimated covariance of the scaled coefficient. -/
def observedSandwich : Matrix (Fin 1) (Fin 1) ℝ :=
  GMM.sandwich (GMM.loading (observedA z d n) (observedV z d y n)⁻¹) (observedV z d y n)

/-- The interval returns the whole line if its scale or variance is nonpositive. -/
def observedInterval (α : ℝ) : Set ℝ :=
  normalContrastInterval (observedFit z d y n 0) (observedSandwich z d y n 0 0)
    (Real.sqrt n) α

theorem observed_prefix_congr {n : ℕ} {z z' : ℕ → Fin 2 → ℝ} {d y d' y' : ℕ → ℝ}
    (hz : ∀ k < n, z k = z' k) (hd : ∀ k < n, d k = d' k) (hy : ∀ k < n, y k = y' k) :
    observedFit z d y n = observedFit z' d' y' n ∧
    observedSandwich z d y n = observedSandwich z' d' y' n ∧
    ∀ α, observedInterval z d y n α = observedInterval z' d' y' n α := by
  have hA : observedA z d n = observedA z' d' n := by
    ext i j
    simp only [observedA, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    rw [hz k h, hd k h]
  have hQ : observedQ z y n = observedQ z' y' n := by
    funext i
    unfold observedQ
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    rw [hz k h, hy k h]
  have hp : observedPreliminary z d y n = observedPreliminary z' d' y' n := by
    unfold observedPreliminary
    rw [hA, hQ]
  have hV : observedV z d y n = observedV z' d' y' n :=
    observedResidualCov_congr hz hd hy (congrFun hp 0)
  have hf : observedFit z d y n = observedFit z' d' y' n := by
    unfold observedFit
    rw [hA, hQ, hV]
  have hs : observedSandwich z d y n = observedSandwich z' d' y' n := by
    unfold observedSandwich
    rw [hA, hV]
  refine ⟨hf, hs, fun α => ?_⟩
  unfold observedInterval
  rw [hf, hs]

end Econometrics.Estimation.TwoStepSample
