module

public import Econometrics.Inference.EfficientScore
import Mathlib.Tactic.Linarith

/-!
# Canonical gradients on a closed tangent span

Hilbert-space part of van der Vaart (1998), §25.3, p. 363, before Theorem 25.20 on p. 366.
The admissible scores need not themselves form a linear subspace.
For centered L² representatives the squared norm equals the variance.
The results compare representations of a fixed derivative. Applying them to
estimators requires a separate argument that the influence represents the
derivative. No convolution theorem is assumed here.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Econometrics.Statistics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed linear span of the available scores, van der Vaart (1998), §25.3, pp. 363–366. -/
abbrev tangentSpan (S : Set H) : Submodule ℝ H :=
  (Submodule.span ℝ S).topologicalClosure

/-- Representation on the score set. The values of D outside S play no role.
Local formulation of the derivative identity in van der Vaart (1998), §25.3, pp. 363–366. -/
def Represents (S : Set H) (D : H → ℝ) (φ : H) : Prop :=
  ∀ s ∈ S, ⟪φ,s⟫ = D s

variable {S : Set H} {D : H → ℝ} {φ ψ : H}

/-- Differences of representatives vanish against the entire closed tangent span. -/
theorem Represents.sub_mem_orthogonal (hφ : Represents S D φ) (hψ : Represents S D ψ) :
    φ - ψ ∈ (tangentSpan S)ᗮ := by
  rw [tangentSpan, Submodule.orthogonal_closure]
  have h : Submodule.span ℝ S ≤ (ℝ ∙ (φ-ψ))ᗮ := by
    apply Submodule.span_le.mpr
    intro u hu
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_left,
      hφ u hu,hψ u hu,sub_self]
  intro v hv
  rw [real_inner_comm]
  exact (h hv) _ (Submodule.mem_span_singleton_self _)

/-- Exact excess squared norm over a representative in the tangent span. -/
theorem Represents.normSq_decomposition (hφ : Represents S D φ) (hψ : Represents S D ψ)
    (hmem : φ ∈ tangentSpan S) : ‖ψ‖^2 = ‖φ‖^2 + ‖ψ - φ‖^2 := by
  have ho : ⟪φ, ψ-φ⟫ = 0 := hψ.sub_mem_orthogonal hφ _ hmem
  simpa only [add_sub_cancel,ho,mul_zero,add_zero] using norm_add_sq_real φ (ψ-φ)

/-- The canonical representative minimizes squared norm. -/
theorem Represents.normSq_le (hφ : Represents S D φ) (hψ : Represents S D ψ)
    (hmem : φ ∈ tangentSpan S) : ‖φ‖^2 ≤ ‖ψ‖^2 := by
  rw [hφ.normSq_decomposition hψ hmem]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Equality in the representation bound characterizes the canonical gradient. -/
theorem Represents.normSq_eq_iff (hφ : Represents S D φ) (hψ : Represents S D ψ)
    (hmem : φ ∈ tangentSpan S) : ‖φ‖^2 = ‖ψ‖^2 ↔ φ = ψ := by
  rw [hφ.normSq_decomposition hψ hmem]
  simp [sub_eq_zero, eq_comm]

variable [CompleteSpace H]

/-- Project any representative onto the closed tangent span, as in
van der Vaart (1998), §25.3, pp. 363–366. -/
noncomputable def canonicalGradient (S : Set H) (φ : H) : H := (tangentSpan S).starProjection φ

theorem canonicalGradient_mem (S : Set H) (φ : H) : canonicalGradient S φ ∈ tangentSpan S :=
  (tangentSpan S).starProjection_apply_mem φ

/-- The projected gradient represents the same derivative on all available scores. -/
theorem Represents.canonical (hφ : Represents S D φ) :
    Represents S D (canonicalGradient S φ) := by
  intro u hu
  have hm : u ∈ tangentSpan S := (Submodule.span ℝ S).le_topologicalClosure
    (Submodule.subset_span hu)
  have ho := inner_efficientScore_nuisance (tangentSpan S) φ u hm
  rw [efficientScore,inner_sub_left,sub_eq_zero] at ho
  exact ho.symm.trans (hφ u hu)

/-- The projection is independent of the initially supplied representative. -/
theorem Represents.canonical_eq (hφ : Represents S D φ) (hψ : Represents S D ψ) :
    canonicalGradient S φ = canonicalGradient S ψ := by
  apply (hφ.canonical.normSq_eq_iff hψ.canonical (canonicalGradient_mem _ _)).mp
  exact le_antisymm (hφ.canonical.normSq_le hψ.canonical (canonicalGradient_mem _ _))
    (hψ.canonical.normSq_le hφ.canonical (canonicalGradient_mem _ _))

/-- For a scalar direction s with derivative one, joined to arbitrary nuisance
scores with zero derivative, the efficient score divided by its squared norm
is the canonical gradient. Local scalar form of §25.4, Lemma 25.25, p. 369. -/
theorem canonicalGradient_eq_normalized_efficientScore (N : Set H) (s : H)
    (hφ : Represents (insert s N) D φ) (hs : D s = 1) (hn : ∀ u ∈ N, D u = 0)
    (hp : 0 < ‖efficientScore (tangentSpan N) s‖ ^ 2) :
    canonicalGradient (insert s N) φ =
      (‖efficientScore (tangentSpan N) s‖ ^ 2)⁻¹ • efficientScore (tangentSpan N) s := by
  let T := tangentSpan N
  let e := efficientScore T s
  have hi : T ≤ tangentSpan (insert s N) :=
    Submodule.topologicalClosure_mono (Submodule.span_mono (Set.subset_insert _ _))
  have hm : s ∈ tangentSpan (insert s N) :=
    (Submodule.span ℝ (insert s N)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_insert _ _))
  have he : e ∈ tangentSpan (insert s N) :=
    (tangentSpan (insert s N)).sub_mem hm (hi (T.starProjection_apply_mem s))
  have hmem := (tangentSpan (insert s N)).smul_mem (‖e‖^2)⁻¹ he
  have hr : Represents (insert s N) D ((‖e‖^2)⁻¹ • e) := by
    intro u hu
    rw [real_inner_smul_left]
    rcases Set.mem_insert_iff.mp hu with h|hu
    · subst u
      have hd : ⟪e,s⟫ = ‖e‖^2 := by
        have hz : ⟪e,T.starProjection s⟫ = 0 :=
          inner_efficientScore_nuisance T s _ (T.starProjection_apply_mem s)
        calc
          _ = ⟪e,e + T.starProjection s⟫ := by rw [show e + T.starProjection s = s from sub_add_cancel _ _]
          _ = _ := by rw [inner_add_right,hz,add_zero,real_inner_self_eq_norm_sq]
      rw [hd,hs,inv_mul_cancel₀ (show ‖e‖^2 ≠ 0 from hp.ne')]
    · have hu' := (Submodule.span ℝ N).le_topologicalClosure (Submodule.subset_span hu)
      rw [show ⟪e,u⟫ = 0 from inner_efficientScore_nuisance T s u hu',hn u hu,mul_zero]
  rw [hφ.canonical_eq hr,canonicalGradient]
  exact Submodule.starProjection_eq_self_iff.mpr hmem

end Econometrics.Statistics
