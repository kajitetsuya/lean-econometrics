module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Efficient scores and nuisance projection -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Matrix

namespace Econometrics.Statistics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The efficient score is the residual after projecting off a closed nuisance
tangent subspace. In a complete score space, closedness supplies the projection. -/
noncomputable def efficientScore (N : Submodule ℝ H) [N.HasOrthogonalProjection] (s : H) : H :=
  s - N.starProjection s

theorem efficientScore_mem_orthogonal (N : Submodule ℝ H) [N.HasOrthogonalProjection] (s : H) :
    efficientScore N s ∈ Nᗮ :=
  N.sub_starProjection_mem_orthogonal s

theorem inner_efficientScore_nuisance (N : Submodule ℝ H) [N.HasOrthogonalProjection]
    (s v : H) (hv : v ∈ N) : ⟪efficientScore N s, v⟫ = 0 :=
  N.starProjection_inner_eq_zero s v hv

/-- For centered square-integrable scores this is the decomposition of their variance
into the efficient component and the variance explained by nuisance scores. -/
theorem efficientScore_normSq_decomposition (N : Submodule ℝ H) [N.HasOrthogonalProjection]
    (s : H) : ‖s‖ ^ 2 = ‖efficientScore N s‖ ^ 2 + ‖N.starProjection s‖ ^ 2 := by
  rw [efficientScore, add_comm, ← N.starProjection_orthogonal_val]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection s N

/-- The adjustment for one nuisance score is its covariance with the target
divided by its variance, times that nuisance score. -/
theorem efficientScore_singleton (v s : H) :
    efficientScore (ℝ ∙ v) s = s - (⟪v, s⟫ / ‖v‖ ^ 2) • v := by
  rw [efficientScore, Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Information matrix of the nuisance score coordinates. -/
noncomputable def nuisanceGram (v : ι → H) : Matrix ι ι ℝ := fun i j ↦ ⟪v i, v j⟫

/-- Covariances of the score of interest with the nuisance coordinates. -/
noncomputable def nuisanceCross (v : ι → H) (s : H) : ι → ℝ := fun i ↦ ⟪v i, s⟫

/-- The linear projection coefficients in the nuisance score coordinates. -/
noncomputable def nuisanceCoefficient (v : ι → H) (s : H) : ι → ℝ :=
  (nuisanceGram v)⁻¹ *ᵥ nuisanceCross v s

theorem nuisanceGram_mulVec_coefficient (v : ι → H) (s : H)
    (h : IsUnit (nuisanceGram v).det) :
    nuisanceGram v *ᵥ nuisanceCoefficient v s = nuisanceCross v s := by
  rw [nuisanceCoefficient, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

/-- With nonsingular nuisance information, the projection solves the Gram system. -/
theorem starProjection_span_nuisance (v : ι → H) (s : H)
    (h : IsUnit (nuisanceGram v).det)
    [(Submodule.span ℝ (Set.range v)).HasOrthogonalProjection] :
    (Submodule.span ℝ (Set.range v)).starProjection s = ∑ i, nuisanceCoefficient v s i • v i := by
  let N := Submodule.span ℝ (Set.range v)
  let c := nuisanceCoefficient v s
  let p : H := ∑ i, c i • v i
  have hmem (i : ι) : v i ∈ N := Submodule.subset_span ⟨i, rfl⟩
  have hp : p ∈ N := Submodule.sum_mem N (fun i _ ↦ N.smul_mem (c i) (hmem i))
  have hAt (i : ι) : ⟪s - p, v i⟫ = 0 := by
    have he := congrFun (nuisanceGram_mulVec_coefficient v s h) i
    change (∑ j, ⟪v i, v j⟫ * c j) = ⟪v i, s⟫ at he
    rw [real_inner_comm, inner_sub_right, sub_eq_zero]
    unfold p
    rw [inner_sum]
    simpa [real_inner_smul_right, mul_comm] using he.symm
  have hOrth : s - p ∈ Nᗮ := by
    have hSpan : N ≤ (ℝ ∙ (s - p))ᗮ := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hAt i)
    intro w hw
    rw [real_inner_comm]
    exact (hSpan hw) _ (Submodule.mem_span_singleton_self _)
  exact Submodule.eq_starProjection_of_mem_orthogonal hp hOrth

/-- Entrywise Schur complement for the efficient information matrix of a vector
target. The two arguments can be any two target-score coordinates. -/
theorem inner_efficientScore_schurComplement (v : ι → H) (s t : H)
    (h : IsUnit (nuisanceGram v).det)
    [(Submodule.span ℝ (Set.range v)).HasOrthogonalProjection] :
    let N := Submodule.span ℝ (Set.range v)
    ⟪efficientScore N s, efficientScore N t⟫ =
      ⟪s, t⟫ - (nuisanceCross v s) ⬝ᵥ ((nuisanceGram v)⁻¹ *ᵥ nuisanceCross v t) := by
  dsimp only
  let N := Submodule.span ℝ (Set.range v)
  have ho : ⟪N.starProjection s, efficientScore N t⟫ = 0 :=
    (efficientScore_mem_orthogonal N t) _ (N.starProjection_apply_mem s)
  calc
    _ = ⟪s, efficientScore N t⟫ := by
      change ⟪s - N.starProjection s, efficientScore N t⟫ = _
      rw [inner_sub_left, ho, sub_zero]
    _ = _ := by
      rw [efficientScore, inner_sub_right, starProjection_span_nuisance v t h, inner_sum]
      simp [dotProduct, nuisanceCross, nuisanceCoefficient, real_inner_comm,
        real_inner_smul_right, mul_comm]

/-- The efficient information of a scalar target is the Schur complement of the
nuisance information matrix. -/
theorem efficientScore_normSq_schurComplement (v : ι → H) (s : H)
    (h : IsUnit (nuisanceGram v).det)
    [(Submodule.span ℝ (Set.range v)).HasOrthogonalProjection] :
    ‖efficientScore (Submodule.span ℝ (Set.range v)) s‖ ^ 2 =
      ‖s‖ ^ 2 - (nuisanceCross v s) ⬝ᵥ ((nuisanceGram v)⁻¹ *ᵥ nuisanceCross v s) := by
  simpa only [real_inner_self_eq_norm_sq] using inner_efficientScore_schurComplement v s s h

end Finite

end Econometrics.Statistics
