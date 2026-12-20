module

import Econometrics.Identification.TwoSampleMoments
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped BigOperators

namespace Econometrics.Identification.TwoSample.Examples

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSpace (Fin 1) := ⊤
local instance : MeasurableSpace Unit := ⊤

private noncomputable def outcomeLaw : Measure Bool := Measure.dirac true
private noncomputable def regressorLaw : Measure (Fin 1) := Measure.dirac 0
private noncomputable def populationLaw : Measure Unit := Measure.dirac ()

private instance : IsProbabilityMeasure outcomeLaw := inferInstanceAs (IsProbabilityMeasure (Measure.dirac true))
private instance : IsProbabilityMeasure regressorLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : Fin 1)))
private instance : IsProbabilityMeasure populationLaw := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))

private noncomputable def q (μ : Measure Bool) : Fin 1 → ℝ :=
  outcomeCrossMoment μ (fun _ _ => 2) (fun _ => 3)

private noncomputable def A (μ : Measure (Fin 1)) : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  (regressorCrossMoment μ (fun _ _ => 1) (fun _ _ => 2)).mulVecLin

private theorem q_value (i : Fin 1) : q outcomeLaw i = 6 := by
  simp [q, outcomeLaw, outcomeCrossMoment]
  norm_num

private theorem A_value (β : Fin 1 → ℝ) (i : Fin 1) : A regressorLaw β i = 2 * β 0 := by
  simp [A, regressorLaw, regressorCrossMoment, Matrix.mulVec,
    dotProduct]

private theorem fit_three : A regressorLaw (fun _ => 3) = q outcomeLaw := by
  have transportY : q outcomeLaw = outcomeCrossMoment populationLaw (fun _ _ => 1) (fun _ => 6) := by
    funext i
    rw [q_value]
    simp [populationLaw, outcomeCrossMoment]
  have transportX : regressorCrossMoment regressorLaw (fun _ _ : Fin 1 => 1) (fun _ (_ : Fin 1) => 2) =
      regressorCrossMoment populationLaw (fun _ _ => 1) (fun _ _ => 2) := by
    ext i k
    simp [regressorCrossMoment, regressorLaw, populationLaw]
  exact transported_moment_eq populationLaw outcomeLaw regressorLaw
    (fun _ _ => 1) (fun _ _ => 2) (fun _ => 6) (fun _ => 0)
    (fun _ _ => 2) (fun _ => 3) (fun _ _ => 1) (fun _ _ => 2) (fun _ => 3)
    (by intro; norm_num) (by intros; exact integrable_const _) (by intros; exact integrable_const _)
    (by intro; simp) ⟨fun _ => integrable_const _, fun _ _ => integrable_const _, transportY, transportX⟩

/-- Two distinct observation spaces give population cross-moments six and two. Their
transported moment equation identifies the coefficient three. -/
example : identifiedSet (compatible q A) observe Model.coefficient (outcomeLaw, regressorLaw) =
    {(fun _ : Fin 1 => (3 : ℝ))} := by
  rw [show Model.coefficient =
    (fun m : Model (Measure Bool) (Measure (Fin 1)) (Fin 1 → ℝ) => id m.coefficient) from rfl,
    identifiedSet_eq]
  ext β
  change β ∈ identifiedSet (fun _ => True) (A regressorLaw) id (q outcomeLaw) ↔ β = fun _ => 3
  simp only [mem_identifiedSet, true_and, id_eq, exists_eq_right]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    rw [A_value, q_value] at hi
    have he : i = 0 := Subsingleton.elim _ _
    rw [he]
    linarith
  · rintro rfl
    exact fit_three

private def sumMap : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

/-- With a rank-deficient cross-moment map, observationally equivalent models can have
different coefficients. Their identified linear contrast still equals the sum. -/
example :
    (¬ PointIdentified (compatible (fun _ : Bool => (1 : ℝ)) (fun _ : ℕ => sumMap))
      observe Model.coefficient (false, 2)) ∧
    PointIdentified (compatible (fun _ : Bool => (1 : ℝ)) (fun _ : ℕ => sumMap))
      observe (fun m => sumMap m.coefficient) (false, 2) := by
  constructor
  · apply not_pointIdentified_of_ne ⟨false, 2, (1, 0)⟩ ⟨false, 2, (0, 1)⟩
    · norm_num [compatible, sumMap]
    · rfl
    · norm_num [compatible, sumMap]
    · rfl
    · intro h
      have hh := congrArg Prod.fst h
      norm_num at hh
  · exact (pointIdentified_contrast_iff (fun _ => 1) (fun _ => sumMap) sumMap
      (false, (2 : ℕ)) (1, 0) (by norm_num [sumMap])).mpr le_rfl

end Econometrics.Identification.TwoSample.Examples
