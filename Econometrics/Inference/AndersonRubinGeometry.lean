module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Fixed-design geometry for the Anderson–Rubin statistic

The index blocks of an adapted orthonormal basis give the included regressors,
the excluded instruments after residualization, and the remaining residual space.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open Submodule

namespace Econometrics.Inference.AndersonRubin

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

/-- Fitting a block of the adapted basis means projecting onto this span. -/
def blockSpan (b : I → E) (indices : J → I) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (b ∘ indices))

private noncomputable def blockBasis (b : OrthonormalBasis I ℝ E) (indices : J ↪ I) :
    OrthonormalBasis J ℝ (blockSpan b indices) :=
  (Module.Basis.span (b.orthonormal.comp indices indices.injective).linearIndependent)
    |>.toOrthonormalBasis (by
      convert! orthonormal_span (b.orthonormal.comp indices indices.injective)
      simp only [Module.Basis.span_apply])

private theorem coe_blockBasis (b : OrthonormalBasis I ℝ E) (indices : J ↪ I) (j : J) :
    (blockBasis b indices j : E) = b (indices j) := by
  let basis : Module.Basis J ℝ (blockSpan b indices) :=
    Module.Basis.span (b.orthonormal.comp indices indices.injective).linearIndependent
  have eqBasis : (blockBasis b indices : J → blockSpan b indices) = basis := by
    unfold blockBasis
    exact Module.Basis.coe_toOrthonormalBasis _ _
  exact (congrArg (fun f : J → blockSpan b indices => (f j : E)) eqBasis).trans
    (Module.Basis.coe_span_apply _ j)

theorem finrank_blockSpan (b : OrthonormalBasis I ℝ E) (indices : J ↪ I) :
    Module.finrank ℝ (blockSpan b indices) = Fintype.card J :=
  finrank_span_eq_card (b.orthonormal.comp indices indices.injective).linearIndependent

/-- The squared projection norm computed as a sum of squared coordinates. -/
noncomputable def blockSumSquares (b : OrthonormalBasis I ℝ E) (indices : J → I) (y : E) : ℝ :=
  ∑ j, ⟪b (indices j), y⟫ ^ 2

theorem norm_projection_sq_eq_blockSumSquares [FiniteDimensional ℝ E]
    (b : OrthonormalBasis I ℝ E) (indices : J ↪ I)
    (y : E) :
    ‖(blockSpan b indices).orthogonalProjectionOnto y‖ ^ 2 = blockSumSquares b indices y := by
  rw [← (blockBasis b indices).sum_sq_inner_right]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left, coe_blockBasis]

omit [Fintype J] in
theorem blockSpan_isOrtho {K : Type*} (b : OrthonormalBasis I ℝ E)
    (first : J → I) (second : K → I) (disjoint : ∀ j k, first j ≠ second k) :
    (blockSpan b first).IsOrtho (blockSpan b second) := by
  rw [blockSpan, blockSpan, Submodule.isOrtho_span]
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  exact b.orthonormal.inner_eq_zero (disjoint j k)

/-- Included, excluded-instrument and residual coordinates. The last two sizes are positive. -/
abbrev CoordinateIndex (Included : Type*) (r s : ℕ) :=
  Included ⊕ (Fin (r + 1) ⊕ Fin (s + 1))

/-- A fixed design in an adapted orthonormal basis. -/
abbrev Design (Included : Type*) (r s : ℕ) (E : Type*) [Fintype Included]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  OrthonormalBasis (CoordinateIndex Included r s) ℝ E

variable {Included : Type*} [Fintype Included] {r s : ℕ}

/-- The coordinates spanning the included-regressor space. -/
def includedIndex : Included ↪ CoordinateIndex Included r s := Function.Embedding.inl

/-- The coordinates spanning the residualized excluded instruments. -/
def instrumentIndex : Fin (r + 1) ↪ CoordinateIndex Included r s :=
  Function.Embedding.inl.trans Function.Embedding.inr

/-- The coordinates left after fitting included regressors and excluded instruments. -/
def residualIndex : Fin (s + 1) ↪ CoordinateIndex Included r s :=
  Function.Embedding.inr.trans Function.Embedding.inr

theorem instrumentSpace_orthogonal_included (b : Design Included r s E) :
    (blockSpan b instrumentIndex).IsOrtho (blockSpan b includedIndex) :=
  blockSpan_isOrtho b instrumentIndex includedIndex (by intro i j; exact Sum.inr_ne_inl)

theorem residualSpace_eq_orthogonal (b : Design Included r s E) :
    blockSpan b residualIndex = ((blockSpan b includedIndex) ⊔ (blockSpan b instrumentIndex))ᗮ := by
  have included (x : Included) : b (includedIndex x) ∈ blockSpan b includedIndex :=
    Submodule.subset_span (Set.mem_range_self x)
  have instrument (j : Fin (r + 1)) : b (instrumentIndex j) ∈ blockSpan b instrumentIndex :=
    Submodule.subset_span (Set.mem_range_self j)
  refine le_antisymm ?_ ?_
  · change (blockSpan b residualIndex).IsOrtho (_ ⊔ _)
    rw [Submodule.isOrtho_sup_right]
    exact ⟨blockSpan_isOrtho b residualIndex includedIndex (by intro i j; exact Sum.inr_ne_inl),
      blockSpan_isOrtho b residualIndex instrumentIndex (by intro i j; simp [residualIndex, instrumentIndex])⟩
  · intro y hy
    have includedZero (i : Included) : ⟪b (Sum.inl i), y⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_left (included i)) hy
    have instrumentZero (j : Fin (r + 1)) : ⟪b (Sum.inr (Sum.inl j)), y⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_right (instrument j)) hy
    nth_rw 1 [← b.sum_repr' y]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [includedZero, instrumentZero, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable {P : Type*} [Fintype P]

/-- The response after subtracting the fitted endogenous contribution under the candidate. -/
def transformedResponse (y : E) (endogenous : P → E) (candidate : P → ℝ) : E :=
  y - ∑ j, candidate j • endogenous j

/-- The structural response generated at the true coefficient vector. -/
def structuralResponse (endogenous : P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (σ : ℝ) (ε : E) : E :=
  (∑ j, trueCoefficient j • endogenous j) + includedEffect + σ • ε

theorem transformedResponse_eq_under_null (endogenous : P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (σ : ℝ) (ε : E) :
    transformedResponse (structuralResponse endogenous trueCoefficient includedEffect σ ε)
      endogenous trueCoefficient = includedEffect + σ • ε := by
  simp only [transformedResponse, structuralResponse]
  abel

theorem blockSumSquares_eq_under_null
    (b : Design Included r s E) (indices : J → CoordinateIndex Included r s)
    (disjoint : ∀ j i, indices j ≠ includedIndex i)
    (endogenous : P → E) (trueCoefficient : P → ℝ)
    (includedEffect : E) (hIncluded : includedEffect ∈ blockSpan b includedIndex)
    (σ : ℝ) (ε : E) :
    blockSumSquares b indices
      (transformedResponse (structuralResponse endogenous trueCoefficient includedEffect σ ε)
        endogenous trueCoefficient) =
    σ ^ 2 * blockSumSquares b indices ε := by
  have orthogonal := blockSpan_isOrtho b indices includedIndex disjoint
  have innerZero (j : J) : ⟪b (indices j), includedEffect⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j))
      (orthogonal.symm hIncluded)
  rw [transformedResponse_eq_under_null, blockSumSquares, blockSumSquares, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_add_right, innerZero, zero_add, real_inner_smul_right, mul_pow]

end Econometrics.Inference.AndersonRubin
