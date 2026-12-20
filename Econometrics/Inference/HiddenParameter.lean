module

public import Econometrics.Statistics.Sampling.HiddenMarkov
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite structural parameter indexing a hidden Markov model

The latent state has its own initial
distribution in each model. The structural parameter is drawn once and held
fixed. Lists are in reverse chronological order, so y :: ys appends one
observation in calendar time. As with the state filter, values at zero evidence
are only algebraic. This file gives no posterior interpretation to those values.
-/

@[expose] public section

open Econometrics.Statistics
open scoped BigOperators

namespace Econometrics.Inference.HiddenParameter
noncomputable section

variable {Θ S O : Type*} [Fintype Θ] [Fintype S] [Fintype O]
  (M : Θ → HiddenMarkov S O) (π : Θ → ℝ)

/-- Prior mixture of observation masses. -/
def evidence (ys : List O) : ℝ := ∑ t, π t * (M t).likelihood ys

/-- Bayes weights of the fixed parameter, distinct from state filtering.
These represent a law only on positive-evidence observations. -/
def posterior (ys : List O) (t : Θ) : ℝ :=
  π t * (M t).likelihood ys / evidence M π ys

/-- Before any observations the posterior is the prior. -/
theorem posterior_nil (hp : ∑ t, π t = 1) : posterior M π [] = π := by
  funext t
  simp [posterior, evidence, HiddenMarkov.likelihood_nil, hp]

/-- A nonnegative prior gives nonnegative parameter weights. -/
theorem posterior_nonneg (hp : ∀ t, 0 ≤ π t) (ys : List O) (t : Θ) :
    0 ≤ posterior M π ys t :=
  div_nonneg (mul_nonneg (hp t) ((M t).likelihood_nonneg ys))
    (Finset.sum_nonneg fun u _ => mul_nonneg (hp u) ((M u).likelihood_nonneg ys))

/-- Positive evidence gives normalized parameter weights, even if the
prior was given only up to a constant. -/
theorem sum_posterior (ys : List O) (h : 0 < evidence M π ys) :
    ∑ t, posterior M π ys t = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self h.ne'

/-- The zero vector is the algebraic fallback on impossible data. -/
theorem impossible (ys : List O) (h : evidence M π ys = 0) :
    posterior M π ys = 0 ∧ ∑ t, posterior M π ys t ≠ 1 := by
  have he : posterior M π ys = 0 := by ext t; simp [posterior,h]
  exact ⟨he, by simp [he]⟩

/-- The marginal likelihood can be updated even when a particular parameter
has already been ruled out by a zero-mass prefix. -/
private theorem factor (m : HiddenMarkov S O) (ys : List O) (y : O) :
    m.likelihood (y :: ys) = m.likelihood ys * m.increment ys y := by
  by_cases h : m.likelihood ys = 0
  · rw [m.likelihood_cons_eq_zero_of_likelihood_eq_zero ys y h, h, zero_mul]
  rw [m.increment_eq,mul_div_cancel₀ _ h]

/-- Repeated conditional-likelihood updates agree with the forward likelihood
even for parameters whose support excludes a prefix. -/
theorem posterior_eq_increments (ys : List O) (t : Θ) :
    posterior M π ys t = π t * (M t).incrementProduct ys /
      (∑ u, π u * (M u).incrementProduct ys) := by
  have he (m : HiddenMarkov S O) (l : List O) : m.likelihood l = m.incrementProduct l := by
    induction l with
    | nil => exact m.likelihood_nil
    | cons y l ih =>
      by_cases h : m.positiveProperPrefixes (y :: l)
      · exact m.likelihood_eq_incrementProduct _ h
      rw [factor, ih, HiddenMarkov.incrementProduct]
  simp only [posterior,evidence,he]

/-- The normalizing constant of one sequential update is the ratio of
successive evidences on positive-mass prefixes. -/
theorem predictive (ys : List O) (y : O) :
    ∑ t, posterior M π ys t * (M t).increment ys y =
      evidence M π (y :: ys) / evidence M π ys := by
  simp only [posterior,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  unfold evidence
  exact Finset.sum_congr rfl fun t _ => by rw [factor, mul_assoc]

/-- Batch and one-step parameter updating agree. Prefix evidence is positive
whenever full evidence is positive and the prior is nonnegative. -/
theorem posterior_cons (ys : List O) (y : O) (t : Θ)
    (hp : ∀ u, 0 ≤ π u) (h : 0 < evidence M π (y :: ys)) :
    posterior M π (y :: ys) t = posterior M π ys t * (M t).increment ys y /
      (∑ u, posterior M π ys u * (M u).increment ys y) := by
  have hprev : evidence M π ys ≠ 0 := by
    intro he
    have hz (u : Θ) : π u * (M u).likelihood ys = 0 := by
      refine le_antisymm ?_ (mul_nonneg (hp u) ((M u).likelihood_nonneg ys))
      exact (Finset.single_le_sum (f := fun t => π t * (M t).likelihood ys)
        (fun t _ => mul_nonneg (hp t) ((M t).likelihood_nonneg ys))
        (Finset.mem_univ u)).trans he.le
    apply h.ne'
    unfold evidence
    exact Finset.sum_eq_zero fun u _ => by rw [factor,← mul_assoc,hz,zero_mul]
  rw [predictive,posterior,posterior,div_mul_eq_mul_div,div_div_div_cancel_right₀ hprev,
    factor,mul_assoc]

end
end Econometrics.Inference.HiddenParameter
