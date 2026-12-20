module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite hidden Markov models with a prior at time zero and first emission at time one. -/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Statistics

/-- Row-stochastic transition and emission masses. The row index is the conditioning state. -/
structure HiddenMarkov (S O : Type*) [Fintype S] [Fintype O] where
  prior : S → ℝ
  transition : S → S → ℝ
  emission : S → O → ℝ
  prior_nonneg : ∀ i, 0 ≤ prior i
  transition_nonneg : ∀ i j, 0 ≤ transition i j
  emission_nonneg : ∀ j y, 0 ≤ emission j y
  sum_prior : ∑ i, prior i = 1
  sum_transition : ∀ i, ∑ j, transition i j = 1
  sum_emission : ∀ j, ∑ y, emission j y = 1

namespace HiddenMarkov

variable {S O : Type*} [Fintype S] [Fintype O] (M : HiddenMarkov S O)

/-- One unnormalized forward step. -/
def step (w : S → ℝ) (y : O) (j : S) : ℝ :=
  ∑ i, w i * (M.transition i j * M.emission j y)

/-- The input list is in reverse chronological order. -/
def forward : List O → S → ℝ
  | [] => M.prior
  | y :: ys => M.step (forward ys) y

/-- Total observation mass. -/
def likelihood (ys : List O) : ℝ := ∑ j, M.forward ys j

/-- Latent paths ending at a fixed state and their joint weights.
A path is stored with its latest state first. -/
def weightedPaths : List O → S → Multiset (List S × ℝ)
  | [], j => {( [j], M.prior j )}
  | y :: ys, j => Finset.univ.val.bind fun i =>
      (weightedPaths ys i).map fun p =>
        (j :: p.1, p.2 * (M.transition i j * M.emission j y))

/-- The forward weight is the joint mass of the observations and terminal state,
computed by summing the products of prior, transition, and emission masses. -/
theorem forward_eq_pathSum (ys : List O) (j : S) :
    M.forward ys j = ((M.weightedPaths ys j).map Prod.snd).sum := by
  induction ys generalizing j with
  | nil => simp [forward, weightedPaths]
  | cons y ys ih =>
    simp only [forward, step, weightedPaths, Multiset.map_bind, Multiset.sum_bind,
      Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_right, ← ih] <;> rfl

/-- The likelihood sums joint weights over every latent path. -/
theorem likelihood_eq_pathSum (ys : List O) :
    M.likelihood ys =
      (((Finset.univ : Finset S).val.bind (M.weightedPaths ys)).map Prod.snd).sum := by
  simp only [likelihood, Multiset.map_bind, Multiset.sum_bind, ← M.forward_eq_pathSum] <;> rfl

theorem forward_nonneg (ys : List O) (j : S) : 0 ≤ M.forward ys j := by
  induction ys generalizing j with
  | nil => exact M.prior_nonneg j
  | cons y ys ih =>
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (ih i) (mul_nonneg (M.transition_nonneg i j) (M.emission_nonneg j y))

theorem likelihood_nonneg (ys : List O) : 0 ≤ M.likelihood ys :=
  Finset.sum_nonneg fun j _ => M.forward_nonneg ys j

theorem likelihood_nil : M.likelihood [] = 1 := M.sum_prior

/-- Summing over every next emission gives the previous prefix mass. -/
theorem sum_likelihood_cons (ys : List O) : ∑ y, M.likelihood (y :: ys) = M.likelihood ys := by
  simp only [likelihood, forward, step]
  rw [Finset.sum_comm]
  have inner (j : S) :
      (∑ y, ∑ i, M.forward ys i * (M.transition i j * M.emission j y)) =
        ∑ i, M.forward ys i * M.transition i j := by
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.mul_sum, M.sum_emission, mul_one]
  simp only [inner]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.sum_transition, mul_one]

/-- The normalized filter. Its values on a zero-mass prefix are only algebraic. -/
noncomputable def posterior (ys : List O) (j : S) : ℝ := M.forward ys j / M.likelihood ys

/-- Exact finite Bayes formula, with the joint numerator computed by path summation. -/
theorem posterior_eq_pathBayes (ys : List O) (j : S) :
    M.posterior ys j =
      ((M.weightedPaths ys j).map Prod.snd).sum /
        (((Finset.univ : Finset S).val.bind (M.weightedPaths ys)).map Prod.snd).sum := by
  unfold posterior
  rw [M.forward_eq_pathSum, M.likelihood_eq_pathSum]

theorem sum_posterior (ys : List O) (h : 0 < M.likelihood ys) :
    ∑ j, M.posterior ys j = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self h.ne'

/-- Conditional mass of the next observation computed from the normalized prefix. -/
noncomputable def increment (ys : List O) (y : O) : ℝ := ∑ j, M.step (M.posterior ys) y j

theorem step_posterior (ys : List O) (y : O) (j : S) :
    M.step (M.posterior ys) y j = M.forward (y :: ys) j / M.likelihood ys := by
  simp only [step, posterior, forward, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [div_eq_mul_inv]
    exact mul_right_comm _ _ _

theorem increment_eq (ys : List O) (y : O) :
    M.increment ys y = M.likelihood (y :: ys) / M.likelihood ys := by
  simp only [increment, step_posterior, ← Finset.sum_div, likelihood]

/-- Update and normalize using only the preceding posterior. -/
theorem posterior_cons (ys : List O) (y : O) (j : S) (h : 0 < M.likelihood ys) :
    M.posterior (y :: ys) j = M.step (M.posterior ys) y j / M.increment ys y := by
  rw [posterior, M.step_posterior, M.increment_eq, div_div_div_cancel_right₀ h.ne']

/-- Product of conditional masses along a prefix. -/
noncomputable def incrementProduct : List O → ℝ
  | [] => 1
  | y :: ys => incrementProduct ys * M.increment ys y

/-- Every proper chronological prefix has strictly positive mass. -/
def positiveProperPrefixes : List O → Prop
  | [] => True
  | _ :: ys => 0 < M.likelihood ys ∧ positiveProperPrefixes ys

theorem likelihood_eq_incrementProduct (ys : List O)
    (h : M.positiveProperPrefixes ys) :
    M.likelihood ys = M.incrementProduct ys := by
  induction ys with
  | nil => exact M.likelihood_nil
  | cons y ys ih =>
    obtain ⟨hprev, htail⟩ := h
    rw [incrementProduct, ← ih htail, M.increment_eq, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hprev.ne']

theorem forward_eq_zero_of_likelihood_eq_zero (ys : List O) (j : S)
    (h : M.likelihood ys = 0) : M.forward ys j = 0 := by
  refine le_antisymm ?_ (M.forward_nonneg ys j)
  calc
    M.forward ys j ≤ M.likelihood ys :=
      Finset.single_le_sum (fun i _ => M.forward_nonneg ys i) (Finset.mem_univ j)
    _ = 0 := h

theorem likelihood_cons_eq_zero_of_likelihood_eq_zero (ys : List O) (y : O)
    (h : M.likelihood ys = 0) : M.likelihood (y :: ys) = 0 := by
  simp [likelihood, forward, step, fun i => M.forward_eq_zero_of_likelihood_eq_zero ys i h]

end HiddenMarkov
end Econometrics.Statistics

