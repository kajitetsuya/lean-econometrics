import Econometrics.Identification.IdentifiedSet
import Mathlib.Basic.Real.Basic

/-! Which features of a pair are identified by its sum? -/
open Econometrics.Identification

namespace Quickstart

def observe (p : ℝ × ℝ) : ℝ := p.1 + p.2

theorem average_identified :
    PointIdentified (fun _ => True) observe (fun p => (p.1 + p.2) / 2) 1 := by
  refine pointIdentified_of_constant (t := 1 / 2) (1, 0) trivial (add_zero _) ?_
  intro p _ hp
  exact congrArg (fun s : ℝ => s / 2) hp

theorem first_not_identified :
    ¬ PointIdentified (fun _ => True) observe Prod.fst 1 :=
  not_pointIdentified_of_ne (1, 0) (0, 1) trivial (add_zero _) trivial (zero_add _) one_ne_zero

theorem impossible :
    ¬ PointIdentified (fun _ => True) (fun _ : ℝ => (0 : ℝ)) id 1 :=
  not_pointIdentified_of_empty (fun _ _ => zero_ne_one)

end Quickstart
