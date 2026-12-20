module

public import Econometrics.Estimation.GMM
import Mathlib.Tactic.Ring

/-!
# Dual representation of a weighted GMM criterion

The identity is pointwise, so the penalty matrix may
vary with the candidate parameter. No exchange of minimization and maximization
is needed.
-/

@[expose] public section

open scoped Matrix

namespace Econometrics.Estimation.GMM

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Completing the square identifies the exact inner optimization loss.
 -/
theorem quadratic_profile_gap (Ω : Matrix I I ℝ) (g : I → ℝ) (hΩ : Ω.PosDef) (a : I → ℝ) :
    criterion Ω⁻¹ g - (2 * (a ⬝ᵥ g) - criterion Ω a) =
      criterion Ω (a - Ω⁻¹ *ᵥ g) := by
  have hs : Ωᵀ = Ω := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ.isHermitian.eq
  have he : Ω *ᵥ (Ω⁻¹ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'),
      Matrix.one_mulVec]
  have hc : (Ω⁻¹ *ᵥ g) ⬝ᵥ (Ω *ᵥ a) = a ⬝ᵥ g := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, he, dotProduct_comm]
  unfold criterion
  rw [Matrix.mulVec_sub, he, sub_dotProduct, dotProduct_sub, dotProduct_sub, hc,
    dotProduct_comm (Ω⁻¹ *ᵥ g) g]
  ring

/-- The value of the quadratic profile is the inverse-weighted GMM criterion,
attained at the inverse-weighted moments.  -/
theorem quadratic_profile (Ω : Matrix I I ℝ) (g : I → ℝ) (hΩ : Ω.PosDef) :
    IsGreatest (Set.range fun a => 2 * (a ⬝ᵥ g) - criterion Ω a) (criterion Ω⁻¹ g) := by
  constructor
  · refine ⟨Ω⁻¹ *ᵥ g, ?_⟩
    have h := quadratic_profile_gap Ω g hΩ (Ω⁻¹ *ᵥ g)
    rw [sub_self, show criterion Ω 0 = 0 by simp [criterion]] at h
    exact (sub_eq_zero.mp h).symm
  · rintro _ ⟨a, rfl⟩
    apply sub_nonneg.mp
    rw [quadratic_profile_gap Ω g hΩ]
    simpa only [criterion, star_trivial] using hΩ.posSemidef.dotProduct_mulVec_nonneg (a - Ω⁻¹ *ᵥ g)

end Econometrics.Estimation.GMM
