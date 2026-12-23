module

import Econometrics.Identification.Couplings
import Econometrics.Identification.Composition
import Mathlib.Tactic.Linarith

/-! # Sharpness regression tests and the cost of dropping a restriction -/

open Econometrics.Identification Set

namespace Econometrics.Examples.SharpBounds

example : PointIdentified (fun _ : ℝ => True) id id 0 := by
  apply pointIdentified_of_bounds (l := 0)
  · exact ⟨0, mem_identifiedSet.mpr ⟨0, trivial, rfl, rfl⟩⟩
  all_goals
    intro x hx
    obtain ⟨m, _, hm, rfl⟩ := mem_identifiedSet.mp hx
    exact le_of_eq (by simp_all)

example : ¬ PointIdentified (fun _ : ℝ => False) id id 0 := by
  simp [PointIdentified, identifiedSet]

example : identifiedSet (fun x : ℝ => x = 0) (fun _ => ()) id () ⊂
    identifiedSet (fun _ : ℝ => True) (fun _ => ()) id () := by
  refine ⟨identifiedSet_subset_of_realize fun x _ _ => ⟨x, trivial, rfl, rfl⟩, ?_⟩
  intro h
  have hx := h (mem_identifiedSet.mpr ⟨1, trivial, rfl, rfl⟩)
  simpa using (mem_identifiedSet.mp hx)

theorem halfOpen : closure (Ico (0 : ℝ) 1) = Icc 0 1 := by
  refine closure_eq_Icc_of_sharp (S := Ico (0 : ℝ) 1) inferInstance ⟨0, le_rfl, zero_lt_one⟩ ?_ ?_
  · exact IsLeast.isGLB ⟨⟨le_rfl, zero_lt_one⟩, fun _ hx => hx.1⟩
  · apply (isLUB_iff_approx (S := Ico (0 : ℝ) 1) (u := 1) (fun _ hx => hx.2.le)).mpr
    intro ε he
    exact ⟨max 0 (1 - ε/2), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩,
      lt_max_of_lt_right (by linarith)⟩

#print axioms identifiedSet_eq_of_realize
#print axioms pointIdentified_of_bounds
#print axioms eq_Icc_of_attained
#print axioms isGLB_iff_approx
#print axioms halfOpen
#print axioms couplings_nonempty
#print axioms ordConnected_coupling_event
#print axioms ordConnected_coupling_integral

end Econometrics.Examples.SharpBounds
