module

public import Econometrics.Causal.RegressionDiscontinuity

/-!
# Local regime switches on one running variable

A jump compares the two regimes whose
conditional means are seen immediately to either side on the support. No condition
on the recorded value at the threshold or away from this neighborhood is needed.
-/

@[expose] public section

namespace Econometrics.Causal.RegressionDiscontinuity.Regression

open Filter Set
open scoped Topology

/-- Local version of `jump_record_switch`. The observed function need only
agree eventually with each regime on its strict side of the support. Identification
from this jump additionally uses `TwoSided` to guarantee uniqueness. -/
theorem jump_record_local (support : Set ℝ) (c : ℝ) (f y₀ y₁ : ℝ → ℝ)
    (he₀ : f =ᶠ[𝓝[support ∩ Iio c] c] y₀)
    (he₁ : f =ᶠ[𝓝[support ∩ Ioi c] c] y₁)
    (h₀ : ContinuousWithinAt y₀ (support ∩ Iio c) c)
    (h₁ : ContinuousWithinAt y₁ (support ∩ Ioi c) c) :
    (record support f).Jump c (y₁ c - y₀ c) := by
  refine ⟨y₀ c, y₁ c, ?_, ?_, rfl⟩
  · apply h₀.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin, he₀] with x hx he
    exact he.symm.trans (Set.indicator_of_mem hx.1 f).symm
  · apply h₁.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin, he₁] with x hx he
    exact he.symm.trans (Set.indicator_of_mem hx.1 f).symm

/-- Two ordered cutoffs within a single population. The middle regime
contributes its right limit at a and its left limit at b. The two local jumps
make no extrapolation of a regime to a nonadjacent threshold. -/
theorem jump_record_two_thresholds (support : Set ℝ) {a b : ℝ} (hab : a < b)
    (y₀ y₁ y₂ : ℝ → ℝ)
    (h₀ : ContinuousWithinAt y₀ (support ∩ Iio a) a)
    (h₁ : ContinuousWithinAt y₁ (support ∩ Ioi a) a)
    (h₁' : ContinuousWithinAt y₁ (support ∩ Iio b) b)
    (h₂ : ContinuousWithinAt y₂ (support ∩ Ioi b) b) :
    let r := record support (fun x => if x < a then y₀ x else if x < b then y₁ x else y₂ x)
    r.Jump a (y₁ a - y₀ a) ∧ r.Jump b (y₂ b - y₁ b) := by
  refine ⟨jump_record_local support a _ y₀ y₁ ?_ ?_ h₀ h₁,
    jump_record_local support b _ y₁ y₂ ?_ ?_ h₁' h₂⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ite_eq_left (mem_Iio.mp hx.2)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)]
      with x hx hxb
    rw [ite_eq_right (not_lt_of_ge (mem_Ioi.mp hx.2).le), ite_eq_left (mem_Iio.mp hxb)]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab)]
      with x hx hxa
    rw [ite_eq_right (not_lt_of_ge (mem_Ioi.mp hxa).le), ite_eq_left (mem_Iio.mp hx.2)]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hbx := mem_Ioi.mp hx.2
    rw [ite_eq_right (not_lt_of_ge (hab.trans hbx).le), ite_eq_right (not_lt_of_ge hbx.le)]

end Econometrics.Causal.RegressionDiscontinuity.Regression
