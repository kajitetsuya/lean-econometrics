module

import Econometrics.Causal.PeerEffects
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Econometrics.Causal.PeerEffects Econometrics.Identification

namespace Econometrics.Causal.Examples.Peers

private def triangle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1,0;0,0,1;1,0,0]

private theorem triangle_rank : RankCondition triangle := by
  intro a b c h
  have h₀ := congrFun (congrFun h (0 : Fin 3)) (0 : Fin 3)
  have h₁ := congrFun (congrFun h (0 : Fin 3)) (1 : Fin 3)
  have h₂ := congrFun (congrFun h (0 : Fin 3)) (2 : Fin 3)
  norm_num [triangle, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] at h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

private def family : Model (Fin 3) := ⟨⟨0,1,2⟩, 1 + (2 : ℝ) • triangle⟩

private theorem family_admissible : family.Admissible triangle := by
  refine ⟨?_,?_,?_⟩
  · simp [family, system]
  · norm_num [family]
  · simp [family,system,loading]

example : PointIdentified (Model.Admissible triangle) (fun z => z.reduced) (fun z => z.slopes)
    family.reduced :=
  family.pointIdentified_slopes triangle triangle_rank family_admissible

private def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

private def p : Model (Fin 2) := ⟨⟨0,0,1⟩,swap⟩

private noncomputable def q : Model (Fin 2) := ⟨⟨1/2,-1/2,1⟩,swap⟩

private theorem p_admissible : p.Admissible swap := by
  refine ⟨?_,?_,?_⟩
  · simp [p,system]
  · norm_num [p]
  · simp [p,system,loading]

private theorem q_admissible : q.Admissible swap := by
  refine ⟨?_,?_,?_⟩
  · let inv : Matrix (Fin 2) (Fin 2) ℝ := !![4/3,2/3;2/3,4/3]
    refine ⟨⟨system swap q.slopes,inv,?_,?_⟩,rfl⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [q,system,swap,inv,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
  · norm_num [q]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [q,system,loading,Matrix.mul_apply,Fin.sum_univ_two] <;>
      norm_num [swap,Matrix.one_apply]

/-- With only two mutually linked units, different exogenous slope systems can
have the same reduced mean operator. Both systems are invertible. -/
example : ¬ PointIdentified (Model.Admissible swap) (fun z => z.reduced) (fun z => z.slopes)
    p.reduced := by
  refine not_pointIdentified_of_ne p q p_admissible rfl q_admissible rfl ?_
  intro he
  have h := congrArg Slopes.endogenous he
  norm_num [p,q] at h

end Econometrics.Causal.Examples.Peers
