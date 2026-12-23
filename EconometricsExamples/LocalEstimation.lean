module

import Econometrics.Estimation.ApproximateRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Consistency without a global uniform law -/

open MeasureTheory Filter Set Econometrics.Estimation Econometrics.Statistics
open scoped Topology
noncomputable section
namespace Econometrics.Examples.LocalEstimation

def objective (a t : ℝ) := -(t-a)^2

/-- Even a tiny nonzero shift destroys a global absolute error bound. -/
theorem unbounded_error {a : ℝ} (ha : a ≠ 0) (K : ℝ) :
    ∃ t, K < |objective a t - objective 0 t| := by
  let t := (K + a^2 + 1) / (2*a)
  have ht : objective a t - objective 0 t = K + 1 := by
    unfold objective t
    field_simp
    ring
  exact ⟨t, ht.symm ▸ (show K < |K + 1| from lt_of_lt_of_le (by linarith) (le_abs_self _))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m fit : ℕ → Ω → ℝ}

/-- The error at the maximum and at zero is just the squared shift. -/
theorem local_quadratic
    (h : TendstoInMeasure μ (fun n ω => m n ω ^ 2) atTop (fun _ => 0)) :
    TendstoInMeasure μ m atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_local_maximizer (Q := objective 0)
    (Qn := fun n ω => objective (m n ω)) ?_ ?_ ?_ h h
  · intro ε he
    refine ⟨ε^2, sq_pos_of_pos he, fun t ht => ?_⟩
    simp only [Real.dist_eq, sub_zero] at ht
    have := pow_le_pow_left₀ he.le ht 2
    simpa [objective] using this
  · intro n
    exact .of_forall fun ω => by simp [objective]
  · intro n
    exact .of_forall fun ω => by simp [objective]; nlinarith [sq_nonneg (m n ω)]

/-- A boundary zero of the positive part is separated only on the search set.
A solver is allowed to fail on a vanishing exceptional event. -/
theorem constrained_root (bad : ℕ → Set Ω)
    (hb : Tendsto (fun n => μ (bad n)) atTop (𝓝 0))
    (hf : ∀ n ω, ω ∉ bad n → fit n ω = |m n ω|)
    (hm : TendstoInMeasure μ (fun n ω => |m n ω|) atTop (fun _ => 0)) :
    TendstoInMeasure μ fit atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_local_root (ψ := fun t : ℝ => max 0 t)
    (ψn := fun n ω t => t - |m n ω|) (fun _ => Ici 0) bad (by simp) ?_ ?_ hb hm hm
  · intro ε he
    refine ⟨ε,he,.of_forall fun _ t ht hd => ?_⟩
    rw [max_eq_right ht]
    simpa [Real.dist_eq] using hd
  · refine .of_forall fun n => .of_forall fun ω hω => ?_
    simp [hf n ω hω]

#print axioms unbounded_error
#print axioms local_quadratic
#print axioms constrained_root
end Econometrics.Examples.LocalEstimation
