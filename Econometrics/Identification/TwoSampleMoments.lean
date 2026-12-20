module

import Econometrics.Identification.Composition

public import Econometrics.Identification.LinearMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Identification from two samples

The instrument–outcome and instrument–regressor laws have separate types. A model is
admissible when its coefficient solves the moment equation assembled from the two laws.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Econometrics.Identification.TwoSample

variable {YLaw XLaw B O T : Type*} [AddCommGroup B] [Module ℝ B]
  [AddCommGroup O] [Module ℝ O]

/-- The two observation laws and a candidate coefficient. -/
structure Model (YLaw XLaw B : Type*) where
  outcomeLaw : YLaw
  regressorLaw : XLaw
  coefficient : B

/-- Observing two laws requires no joint outcome–regressor experiment. -/
def observe (m : Model YLaw XLaw B) : YLaw × XLaw := (m.outcomeLaw, m.regressorLaw)

/-- The transported moment equation evaluated at a candidate model. -/
def compatible (outcomeMoment : YLaw → O) (regressorMoment : XLaw → B →ₗ[ℝ] O)
    (m : Model YLaw XLaw B) : Prop :=
  regressorMoment m.regressorLaw m.coefficient = outcomeMoment m.outcomeLaw

/-- The observational fiber has precisely the targets attainable by solving the assembled
moment equation. -/
theorem identifiedSet_eq (outcomeMoment : YLaw → O)
    (regressorMoment : XLaw → B →ₗ[ℝ] O) (target : B → T) (laws : YLaw × XLaw) :
    identifiedSet (compatible outcomeMoment regressorMoment) observe
        (fun m => target m.coefficient) laws =
      identifiedSet (fun _ => True) (regressorMoment laws.2) target (outcomeMoment laws.1) := by
  apply identifiedSet_eq_of_realize
  · rintro ⟨y, x, β⟩ hfit hobs
    change (y, x) = laws at hobs
    subst laws
    exact ⟨β, trivial, hfit, rfl⟩
  · intro β _ hfit
    exact ⟨⟨laws.1, laws.2, β⟩, hfit, rfl, rfl⟩

/-- Given a compatible coefficient, the two laws identify a linear contrast exactly when
it vanishes on the kernel of the regressor moment. -/
theorem pointIdentified_contrast_iff [AddCommGroup T] [Module ℝ T]
    (outcomeMoment : YLaw → O) (regressorMoment : XLaw → B →ₗ[ℝ] O)
    (target : B →ₗ[ℝ] T) (laws : YLaw × XLaw) (β : B)
    (hfit : regressorMoment laws.2 β = outcomeMoment laws.1) :
    PointIdentified (compatible outcomeMoment regressorMoment) observe
        (fun m => target m.coefficient) laws ↔
      (regressorMoment laws.2).ker ≤ target.ker := by
  unfold PointIdentified
  rw [identifiedSet_eq]
  exact pointIdentified_linearMap_iff_ker_le _ target hfit

/-- Given a compatible coefficient, the two laws identify the entire vector exactly
when the regressor moment has a trivial kernel. -/
theorem pointIdentified_coefficient_iff (outcomeMoment : YLaw → O)
    (regressorMoment : XLaw → B →ₗ[ℝ] O) (laws : YLaw × XLaw) (β : B)
    (hfit : regressorMoment laws.2 β = outcomeMoment laws.1) :
    PointIdentified (compatible outcomeMoment regressorMoment) observe Model.coefficient laws ↔
      (regressorMoment laws.2).ker = ⊥ := by
  unfold PointIdentified
  rw [show Model.coefficient = (fun m : Model YLaw XLaw B => id m.coefficient) from rfl,
    identifiedSet_eq]
  exact pointIdentified_coefficient_iff_ker_eq_bot _ hfit

section Population

variable {Ω ΩY ΩX I K : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩY]
  [MeasurableSpace ΩX] [Fintype K]

/-- The instrument-weighted outcome moment under one law. -/
noncomputable def outcomeCrossMoment (μ : Measure Ω) (z : Ω → I → ℝ) (y : Ω → ℝ) :
    I → ℝ :=
  fun i => ∫ ω, z ω i * y ω ∂μ

/-- The instrument-weighted regressor moment under one law. -/
noncomputable def regressorCrossMoment (μ : Measure Ω)
    (z : Ω → I → ℝ) (x : Ω → K → ℝ) : Matrix I K ℝ :=
  Matrix.of fun i k => ∫ ω, z ω i * x ω k ∂μ

/-- Transport compares well-defined moments of the two observation laws to the target
moments. The arrays may come from different observation spaces. -/
structure MomentTransport (μ : Measure Ω) (μY : Measure ΩY) (μX : Measure ΩX)
    (z : Ω → I → ℝ) (x : Ω → K → ℝ) (y : Ω → ℝ)
    (zY : ΩY → I → ℝ) (yY : ΩY → ℝ) (zX : ΩX → I → ℝ) (xX : ΩX → K → ℝ) : Prop where
  outcomeIntegrable : ∀ i, Integrable (fun ω => zY ω i * yY ω) μY
  regressorIntegrable : ∀ i k, Integrable (fun ω => zX ω i * xX ω k) μX
  outcome_eq : outcomeCrossMoment μY zY yY = outcomeCrossMoment μ z y
  regressor_eq : regressorCrossMoment μX zX xX = regressorCrossMoment μ z x

/-- Structural validity in the target population and transport of the two moment arrays
imply the moment equation assembled from the two separate observation laws. -/
theorem transported_moment_eq
    (μ : Measure Ω) (μY : Measure ΩY) (μX : Measure ΩX)
    (z : Ω → I → ℝ) (x : Ω → K → ℝ) (y u : Ω → ℝ)
    (zY : ΩY → I → ℝ) (yY : ΩY → ℝ) (zX : ΩX → I → ℝ) (xX : ΩX → K → ℝ)
    (β : K → ℝ) (structural : ∀ ω, y ω = ∑ k, x ω k * β k + u ω)
    (crossIntegrable : ∀ i k, Integrable (fun ω => z ω i * x ω k) μ)
    (errorIntegrable : ∀ i, Integrable (fun ω => z ω i * u ω) μ)
    (valid : ∀ i, (∫ ω, z ω i * u ω ∂μ) = 0)
    (transport : MomentTransport μ μY μX z x y zY yY zX xX) :
    (regressorCrossMoment μX zX xX).mulVecLin β = outcomeCrossMoment μY zY yY := by
  rw [transport.outcome_eq, transport.regressor_eq]
  funext i
  change (∑ k, (∫ ω, z ω i * x ω k ∂μ) * β k) =
    ∫ ω, z ω i * y ω ∂μ
  simp_rw [structural, mul_add, Finset.mul_sum, ← mul_assoc]
  have hi (k : K) : Integrable (fun ω => z ω i * x ω k * β k) μ :=
    (crossIntegrable i k).mul_const _
  rw [integral_add (integrable_finsetSum _ (fun k _ => hi k)) (errorIntegrable i),
    valid i, add_zero, integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [integral_mul_const]

end Population
end Econometrics.Identification.TwoSample
