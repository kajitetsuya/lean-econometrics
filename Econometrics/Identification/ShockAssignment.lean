module

public import Econometrics.Identification.ConditionalMoments
public import Econometrics.Estimation.ShiftShareIV
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Common conditional shock means and population orthogonality

A conditioning cell fixes the exposure weights and aggregated errors. The joint law
of cells and shock states can include arbitrary dependence across shocks.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Identification

namespace FiniteJointLaw

variable {C S J : Type*} [Fintype C] [Fintype S]

/-- The conditional mean of a shock in a positive-mass conditioning cell. -/
noncomputable def conditionalShockMean (law : FiniteJointLaw C S) (shock : S → J → ℝ)
    (cell : C) (j : J) : ℝ :=
  (∑ state, law.mass cell state * shock state j) / law.zMass cell

variable [Fintype J]

/-- The population expectation of the weighted shock-error product. The weight times the
aggregated error for each shock is fixed by the conditioning cell. -/
def expectedWeightedShockError (law : FiniteJointLaw C S) (shock : S → J → ℝ)
    (weightedError : C → J → ℝ) : ℝ :=
  ∑ cell, ∑ state, law.mass cell state * ∑ j, weightedError cell j * shock state j

/-- The population mean of the total weighted error, averaging over conditioning cells. -/
def expectedWeightedError (law : FiniteJointLaw C S) (weightedError : C → J → ℝ) : ℝ :=
  ∑ cell, law.zMass cell * ∑ j, weightedError cell j

private theorem shockMoment_eq_cellMean (law : FiniteJointLaw C S) (shock : S → J → ℝ)
    (weightedError : C → J → ℝ) (center : C → ℝ)
    (common : ∀ cell, 0 < law.zMass cell → ∀ j, law.conditionalShockMean shock cell j = center cell)
    (cell : C) :
    (∑ state, law.mass cell state * ∑ j, weightedError cell j * shock state j) =
      center cell * law.zMass cell * ∑ j, weightedError cell j := by
  have hShock (j : J) :
      (∑ state, law.mass cell state * shock state j) = center cell * law.zMass cell := by
    by_cases hpos : 0 < law.zMass cell
    · exact (div_eq_iff hpos.ne').mp (common cell hpos j)
    · have zeroMass (state : S) : law.mass cell state = 0 :=
        law.mass_eq_zero_of_not_pos_zMass hpos state
      simp [FiniteJointLaw.zMass, zeroMass]
  calc
    _ = ∑ j, weightedError cell j * ∑ state, law.mass cell state * shock state j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun state _ => by ring
    _ = _ := by
      simp only [hShock, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- If shocks share one mean across shocks and conditioning states, the weighted shock-error
moment equals that mean times the unconditional weighted-error mean. -/
theorem expectedWeightedShockError_eq_commonMean_mul (law : FiniteJointLaw C S)
    (shock : S → J → ℝ) (weightedError : C → J → ℝ) (center : ℝ)
    (common : ∀ cell, 0 < law.zMass cell → ∀ j, law.conditionalShockMean shock cell j = center) :
    law.expectedWeightedShockError shock weightedError = center * law.expectedWeightedError weightedError := by
  unfold expectedWeightedShockError expectedWeightedError
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun cell _ =>
    (shockMoment_eq_cellMean law shock weightedError (fun _ => center) common cell).trans (mul_assoc _ _ _)

/-- A common conditional shock mean and unconditional centering of the weighted error imply
population orthogonality. The finite-cell assumption does not impose shock independence. -/
theorem expectedWeightedShockError_eq_zero (law : FiniteJointLaw C S)
    (shock : S → J → ℝ) (weightedError : C → J → ℝ) (center : ℝ)
    (common : ∀ cell, 0 < law.zMass cell → ∀ j, law.conditionalShockMean shock cell j = center)
    (errorCentering : law.expectedWeightedError weightedError = 0) :
    law.expectedWeightedShockError shock weightedError = 0 := by
  rw [law.expectedWeightedShockError_eq_commonMean_mul shock weightedError center common, errorCentering, mul_zero]

/-- If the shared shock mean varies by cell, pointwise centering of weighted errors suffices
for the same population orthogonality. -/
theorem expectedWeightedShockError_eq_zero_of_cellCentering (law : FiniteJointLaw C S)
    (shock : S → J → ℝ) (weightedError : C → J → ℝ) (center : C → ℝ)
    (common : ∀ cell, 0 < law.zMass cell → ∀ j, law.conditionalShockMean shock cell j = center cell)
    (errorCentering : ∀ cell, ∑ j, weightedError cell j = 0) :
    law.expectedWeightedShockError shock weightedError = 0 := by
  unfold expectedWeightedShockError
  simp only [shockMoment_eq_cellMean law shock weightedError center common, errorCentering, mul_zero,
    Finset.sum_const_zero]

/-- The unit-level shift-share moment is zero under a common conditional shock mean and
unconditional centering of the weighted unit errors. The design and error array may depend on
the conditioning cell. -/
theorem expectedShiftShareUnitMoment_eq_zero {I : Type*} [Fintype I] (law : FiniteJointLaw C S)
    (design : C → Econometrics.Estimation.ShiftShareIV.Design I J)
    (shock : S → J → ℝ) (error : C → I → ℝ) (center : ℝ)
    (common : ∀ cell, 0 < law.zMass cell → ∀ j, law.conditionalShockMean shock cell j = center)
    (errorCentering : (∑ cell, law.zMass cell * ∑ i, (design cell).weight i * error cell i) = 0) :
    (∑ cell, ∑ state, law.mass cell state * (design cell).unitMoment (shock state) (error cell)) = 0 := by
  let weightedError (cell : C) (j : J) :=
    (design cell).shockMass j * (design cell).shockAverage (error cell) j
  have hCenter : law.expectedWeightedError weightedError = 0 := by
    simpa only [expectedWeightedError, weightedError,
      Econometrics.Estimation.ShiftShareIV.Design.sum_shockMass_mul_average] using errorCentering
  have hMoment (cell : C) (state : S) :
      (design cell).unitMoment (shock state) (error cell) =
        ∑ j, weightedError cell j * shock state j := by
    rw [(design cell).unitMoment_eq_shockMoment]
    unfold Econometrics.Estimation.ShiftShareIV.Design.shockMoment weightedError
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hMoment]
  exact law.expectedWeightedShockError_eq_zero shock weightedError center common hCenter

end FiniteJointLaw

end Econometrics.Identification
