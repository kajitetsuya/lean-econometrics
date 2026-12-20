module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing approximate profile minimizers

The arguments are deterministic. Each can be used on a common event on which the
bounds hold, even for a fitted critic and a random parameter. No interchange of
infimum and supremum is used.
-/

@[expose] public section

namespace Econometrics.Estimation

variable {Θ C : Type*}

/-- Directional comparison of fitted and population objectives.
Only underestimation at the fit and overestimation at the comparator matter. -/
theorem population_gap_le_of_comparison {V W : Θ → ℝ} {fit θ : Θ} {a b η : ℝ}
    (hfit : V fit - W fit ≤ a) (hθ : W θ - V θ ≤ b) (hopt : W fit ≤ W θ + η) :
    V fit - V θ ≤ a + b + η := by
  linarith

/-- Comparison with the infimum. The infimum need not be attained. -/
theorem gap_le_of_forall_comparisons {V : Θ → ℝ} {s : Set Θ} {fit : Θ} {m e : ℝ}
    (hm : IsGLB (V '' s) m) (h : ∀ t ∈ s, V fit - V t ≤ e) :
    V fit - m ≤ e := by
  apply sub_le_comm.mp
  apply hm.2
  rintro _ ⟨t,ht,rfl⟩
  exact sub_le_comm.mp (h t ht)

/-- Error decomposition for a profiled criterion.
The full population profile is needed as a supremum at the comparator.
At the fit it suffices that the desired value lies at most A above the restricted
population supremum v. The fitted critic is feasible, with inner error B required
only at the fit. The two sampling errors cost U each. No maximizer is required. -/
theorem profile_gap_le {F R : Θ → Set C} {L l : Θ → C → ℝ} {V : Θ → ℝ}
    {g : Θ → C} {fit θ : Θ} {v A U B η : ℝ}
    (hV : IsLUB (L θ '' F θ) (V θ)) (hv : IsLUB (L fit '' R fit) v)
    (hsub : R θ ⊆ F θ) (hg : ∀ t, g t ∈ R t)
    (hA : V fit - v ≤ A) (hU : ∀ t, ∀ f ∈ R t, |l t f - L t f| ≤ U)
    (hB : ∀ f ∈ R fit, l fit f ≤ l fit (g fit) + B)
    (hη : l fit (g fit) ≤ l θ (g θ) + η) :
    V fit - V θ ≤ A + 2 * U + B + η := by
  have hu : v ≤ l fit (g fit) + B + U := by
    apply hv.2
    rintro _ ⟨f,hf,rfl⟩
    have hp := (abs_le.mp (hU fit f hf)).1
    have hb := hB f hf
    change L fit f ≤ _
    linarith
  have hc : L θ (g θ) ≤ V θ := hV.1 ⟨g θ,hsub (hg θ),rfl⟩
  have hs := (abs_le.mp (hU θ (g θ) (hg θ))).2
  have hi : V fit - l fit (g fit) ≤ A + U + B := by linarith
  have hj : l θ (g θ) - V θ ≤ U := by linarith
  have hd := population_gap_le_of_comparison (V := V) (W := fun t => l t (g t)) hi hj hη
  linarith

end Econometrics.Estimation
