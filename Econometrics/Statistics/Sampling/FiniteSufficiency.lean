module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Rao–Blackwell and Lehmann–Scheffé for finite experiments -/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Statistics
namespace FiniteExperiment

variable {Θ X S : Type*} [Fintype X]

/-- A finite experiment with a real probability mass function at each parameter. -/
structure Model (Θ X : Type*) [Fintype X] where
  mass : Θ → X → ℝ
  nonneg : ∀ θ x, 0 ≤ mass θ x
  total : ∀ θ, ∑ x, mass θ x = 1

variable (P : Model Θ X) (T : X → S)

/-- Pointwise finite expectation. -/
def Model.mean (θ : Θ) (u : X → ℝ) : ℝ := ∑ x, P.mass θ x * u x

/-- Finite variance. -/
def Model.variance (θ : Θ) (u : X → ℝ) : ℝ := P.mean θ (fun x => (u x - P.mean θ u)^2)

/-- Two estimators agree almost surely when they agree on every positive-mass atom. -/
def Model.Agree (θ : Θ) (u v : X → ℝ) : Prop := ∀ x, 0 < P.mass θ x → u x = v x

/-- Every parameter value gives the prescribed expectation. -/
def Model.Unbiased (u : X → ℝ) (target : Θ → ℝ) : Prop := ∀ θ, P.mean θ u = target θ

/-- Total probability at a statistic value. -/
noncomputable def Model.fiberMass (θ : Θ) (s : S) : ℝ :=
  open Classical in ∑ x, if T x = s then P.mass θ x else 0

/-- A common conditional mass function for the positive-probability fibers.
On null fibers the averaged estimator can use any value. -/
structure FiberLaw where
  kernel : S → X → ℝ
  nonneg : ∀ s x, 0 ≤ kernel s x
  conditional : ∀ θ s x, 0 < P.fiberMass T θ s →
    P.fiberMass T θ s * kernel s x = (open Classical in if T x = s then P.mass θ x else 0)

/-- Completeness is parameterwise almost-sure vanishing on the observed sample space. -/
def Model.Complete : Prop :=
  ∀ g : S → ℝ, (∀ θ, P.mean θ (g ∘ T) = 0) → ∀ θ, P.Agree θ (g ∘ T) (fun _ => 0)

open Model

variable {P T}

/-- Finite conditional averaging using the common fiber law. -/
def FiberLaw.average (K : FiberLaw P T) (u : X → ℝ) (s : S) : ℝ :=
  ∑ x, K.kernel s x * u x

variable [Fintype S]

private theorem sum_by_fiber (f : X → ℝ) :
    (open Classical in ∑ s : S, ∑ x : X, if T x = s then f x else 0) = ∑ x, f x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (T x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [Fintype S] in
private theorem fiber_nonneg (θ : Θ) (s : S) : 0 ≤ P.fiberMass T θ s := by
  classical
  exact Finset.sum_nonneg fun x _ => by split <;> simp [P.nonneg]

omit [Fintype S] in
private theorem mass_eq_zero_of_fiber (θ : Θ) {s : S} {x : X} (hx : T x = s)
    (h : P.fiberMass T θ s = 0) : P.mass θ x = 0 := by
  classical
  have hle := Finset.single_le_sum
    (s := Finset.univ) (f := fun y => if T y = s then P.mass θ y else 0)
    (fun y _ => by split <;> simp [P.nonneg]) (Finset.mem_univ x)
  rw [ite_eq_left hx, ← fiberMass, h] at hle
  exact le_antisymm hle (P.nonneg θ x)

omit [Fintype S] in
private theorem factor (K : FiberLaw P T) (θ : Θ) (s : S) (x : X) :
    P.fiberMass T θ s * K.kernel s x =
      (open Classical in if T x = s then P.mass θ x else 0) := by
  classical
  rcases (fiber_nonneg (P := P) (T := T) θ s).eq_or_lt with h | h
  · rw [← h, zero_mul]
    split
    · next hx => exact (mass_eq_zero_of_fiber θ hx h.symm).symm
    · rfl
  · exact K.conditional θ s x h

private theorem fiber_expectation (K : FiberLaw P T) (θ : Θ) (u : X → ℝ)
    (g : S → ℝ) :
    P.mean θ (fun x => u x * g (T x)) =
      ∑ s, (P.fiberMass T θ s * K.average u s) * g s := by
  classical
  unfold mean
  rw [← sum_by_fiber (T := T)]
  apply Finset.sum_congr rfl
  intro s _
  unfold FiberLaw.average
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc (P.fiberMass T θ s) (K.kernel s x) (u x), factor K θ s x]
  by_cases hx : T x = s <;> simp [hx, mul_assoc]

private theorem statistic_expectation (θ : Θ) (g : S → ℝ) :
    P.mean θ (g ∘ T) = ∑ s, P.fiberMass T θ s * g s := by
  classical
  unfold mean
  rw [← sum_by_fiber (T := T)]
  apply Finset.sum_congr rfl
  intro s _
  simp only [fiberMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : T x = s <;> simp [hx]

/-- Conditional averaging preserves expectation at every parameter. -/
theorem FiberLaw.mean_average (K : FiberLaw P T) (θ : Θ) (u : X → ℝ) :
    P.mean θ (K.average u ∘ T) = P.mean θ u := by
  rw [statistic_expectation]
  simpa using (fiber_expectation K θ u (fun _ => 1)).symm

/-- Residuals are orthogonal to every function of the statistic. -/
theorem FiberLaw.residual_orthogonal (K : FiberLaw P T) (θ : Θ) (u : X → ℝ)
    (g : S → ℝ) :
    P.mean θ (fun x => (u x - K.average u (T x)) * g (T x)) = 0 := by
  have h : P.mean θ (fun x => (u x - K.average u (T x)) * g (T x)) =
      P.mean θ (fun x => u x * g (T x)) -
        P.mean θ ((fun s => K.average u s * g s) ∘ T) := by
    simp only [mean, Function.comp_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h, fiber_expectation K, statistic_expectation]
  simp only [mul_assoc, sub_self]

/-- Rao–Blackwell's exact finite variance decomposition. -/
theorem FiberLaw.variance_eq (K : FiberLaw P T) (θ : Θ) (u : X → ℝ) :
    P.variance θ u = P.variance θ (K.average u ∘ T) +
      P.mean θ (fun x => (u x - K.average u (T x))^2) := by
  have hz := K.residual_orthogonal θ u (fun s => K.average u s - P.mean θ u)
  unfold variance
  rw [K.mean_average]
  simp only [mean, Function.comp_apply] at hz ⊢
  calc
    _ = ∑ x, (P.mass θ x * (K.average u (T x) - (∑ y, P.mass θ y * u y))^2 +
        P.mass θ x * (u x - K.average u (T x))^2 +
        2 * (P.mass θ x * ((u x - K.average u (T x)) *
          (K.average u (T x) - (∑ y, P.mass θ y * u y))))) := by
      congr 1
      funext x
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz]; ring

private theorem residual_nonneg (θ : Θ) (u v : X → ℝ) :
    0 ≤ P.mean θ (fun x => (u x - v x)^2) := by
  exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg θ x) (sq_nonneg _)

/-- Conditional averaging weakly reduces the variance. -/
theorem FiberLaw.variance_average_le (K : FiberLaw P T) (θ : Θ) (u : X → ℝ) :
    P.variance θ (K.average u ∘ T) ≤ P.variance θ u := by
  rw [K.variance_eq θ u]
  exact le_add_of_nonneg_right (residual_nonneg θ u _)

/-- The variance is unchanged exactly when the original estimator agrees almost surely
with its conditional average. -/
theorem FiberLaw.variance_average_eq_iff (K : FiberLaw P T) (θ : Θ) (u : X → ℝ) :
    P.variance θ (K.average u ∘ T) = P.variance θ u ↔ P.Agree θ u (K.average u ∘ T) := by
  rw [K.variance_eq θ u]
  constructor
  · intro heq x hx
    have h : P.mean θ (fun y => (u y - K.average u (T y))^2) = 0 := by linarith
    have hterm := Finset.single_le_sum (s := Finset.univ)
      (f := fun y => P.mass θ y * (u y - K.average u (T y))^2)
      (fun y _ => mul_nonneg (P.nonneg θ y) (sq_nonneg _)) (Finset.mem_univ x)
    change _ ≤ P.mean θ _ at hterm
    rw [h] at hterm
    have : (u x - K.average u (T x))^2 = 0 := by
      exact le_antisymm (nonpos_of_mul_nonpos_right hterm hx) (sq_nonneg _)
    have hz := mul_eq_zero.mp (by simpa only [pow_two] using this :
      (u x - K.average u (T x)) * (u x - K.average u (T x)) = 0)
    exact sub_eq_zero.mp (hz.elim id id)
  · intro h
    have hz : P.mean θ (fun x => (u x - K.average u (T x))^2) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rcases (P.nonneg θ x).eq_or_lt with hm | hm
      · simp [← hm]
      · exact by simp [show u x = K.average u (T x) from h x hm]
    rw [hz, add_zero]

private theorem variance_congr (θ : Θ) {u v : X → ℝ}
    (h : P.Agree θ u v) : P.variance θ u = P.variance θ v := by
  have hw (f : ℝ → ℝ) : P.mean θ (fun x => f (u x)) = P.mean θ (fun x => f (v x)) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases (P.nonneg θ x).eq_or_lt with hm | hm
    · simp [← hm]
    · simp only [h x hm]
  have he := hw id
  unfold variance
  rw [show P.mean θ u = P.mean θ v from he]
  exact hw (fun y => (y - P.mean θ v)^2)

/-- Lehmann–Scheffé on finite sample spaces. Every unbiased function of a complete
sufficient statistic minimizes variance among all unbiased estimators, and equality at a
parameter forces agreement almost surely at that parameter. -/
theorem FiberLaw.umvu (K : FiberLaw P T) (hc : P.Complete T) {g : S → ℝ}
    {target : Θ → ℝ} (hg : P.Unbiased (g ∘ T) target) {u : X → ℝ}
    (hu : P.Unbiased u target) (θ : Θ) :
    P.variance θ (g ∘ T) ≤ P.variance θ u ∧
      (P.variance θ (g ∘ T) = P.variance θ u ↔ P.Agree θ u (g ∘ T)) := by
  have hm (a : Θ) : P.mean a ((fun s => K.average u s - g s) ∘ T) =
      P.mean a (K.average u ∘ T) - P.mean a (g ∘ T) := by
    simp only [mean, Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
  have hc' := hc (fun s => K.average u s - g s) (fun a => by
    rw [hm a, K.mean_average a u, hu a, hg a, sub_self])
  have ha : P.Agree θ (K.average u ∘ T) (g ∘ T) := fun x hx => sub_eq_zero.mp (hc' θ x hx)
  rw [← variance_congr θ ha]
  exact ⟨K.variance_average_le θ u, (K.variance_average_eq_iff θ u).trans
    (forall_congr' fun x => forall_congr' fun hx => by rw [ha x hx])⟩

end FiniteExperiment
end Econometrics.Statistics
