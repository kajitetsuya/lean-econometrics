module

public import Econometrics.Causal.FuzzyRegressionDiscontinuity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Identification and pooling with one cutoff per observed group

The input contains group-specific
regressions on their own supports. Pooling here means aggregating identified
jumps with supplied weights. No assumption about density weights at the
cutoffs, extrapolation, or a common treatment effect is needed.
-/

@[expose] public section

open Econometrics.Identification

namespace Econometrics.Causal.RegressionDiscontinuity.MultipleCutoffs

variable {G : Type*} {U : G → Type*} [∀ g, Fintype (U g)]

/-- Every group's sharp effect is
identified jointly, even when two different groups use the same cutoff. -/
theorem sharp (c : G → ℝ) (m : G → SharpModel)
    (hm : ∀ g, (m g).Admissible (c g)) :
    PointIdentified (fun p : G → SharpModel => ∀ g, (p g).Admissible (c g))
      (fun p g => SharpModel.observed (c g) (p g))
      (fun p g => SharpModel.effect (c g) (p g))
      (fun g => SharpModel.observed (c g) (m g)) := by
  refine pointIdentified_of_constant m hm rfl (t := fun g => SharpModel.effect (c g) (m g)) ?_
  intro p hp he
  funext g
  have hj := SharpModel.observed_jump (c g) (p g) (hp g)
  have ho : SharpModel.observed (c g) (p g) = SharpModel.observed (c g) (m g) :=
    congrFun he g
  rw [ho] at hj
  exact Regression.jump_unique (hm g).1 hj (SharpModel.observed_jump _ _ (hm g))

/-- Response-type spaces may differ
across groups. Each group has a positive receipt jump and monotone receipt. -/
theorem fuzzy (c : G → ℝ) (m : ∀ g, FuzzyModel (U g))
    (hm : ∀ g, (m g).Admissible (c g)) :
    PointIdentified (fun p : ∀ g, FuzzyModel (U g) => ∀ g, (p g).Admissible (c g))
      (fun p g => FuzzyModel.observed (c g) (p g))
      (fun p g => FuzzyModel.complierMean (c g) (p g))
      (fun g => FuzzyModel.observed (c g) (m g)) := by
  refine pointIdentified_of_constant m hm rfl
    (t := fun g => FuzzyModel.complierMean (c g) (m g)) ?_
  intro p hp he
  funext g
  have hj := FuzzyModel.observed_waldJump (c g) (p g) (hp g)
  have ho : FuzzyModel.observed (c g) (p g) = FuzzyModel.observed (c g) (m g) :=
    congrFun he g
  rw [ho] at hj
  exact FuzzyModel.waldJump_unique (hm g).support (hm g).support hj
    (FuzzyModel.observed_waldJump _ _ (hm g))

/-- Given observed outcome and
receipt jumps y and d, the ratio of pooled jumps is a convex combination
of local complier effects with weights proportional to w times d. -/
theorem pooled_wald [Fintype G] (c : G → ℝ) (m : ∀ g, FuzzyModel (U g))
    (hm : ∀ g, (m g).Admissible (c g)) (w y d : G → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hn : ∑ g, w g = 1)
    (hy : ∀ g, (FuzzyModel.observed (c g) (m g)).1.Jump (c g) (y g))
    (hd : ∀ g, (FuzzyModel.observed (c g) (m g)).2.Jump (c g) (d g)) :
    let D := ∑ g, w g * d g
    let weight := fun g => w g * d g / D
    0 < D ∧ (∀ g, 0 ≤ weight g) ∧ (∑ g, weight g) = 1 ∧
      (∑ g, w g * y g) / D =
        ∑ g, weight g * FuzzyModel.complierMean (c g) (m g) := by
  intro D weight
  have hp (g : G) : 0 < d g := by
    have hs : (FuzzyModel.observed (c g) (m g)).2.TwoSided (c g) := (hm g).support
    rw [Regression.jump_unique hs (hd g)
      (FuzzyModel.observed_receiptJump _ _ (hm g).receiptContinuous)]
    exact (hm g).firstStage
  have hD : 0 < D := by
    have hx : ∃ g, 0 < w g := by
      by_contra! hneg
      have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hneg i)
      rw [hn] at h
      exact one_pos.not_ge h
    obtain ⟨g,hpos⟩ := hx
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hp i).le)
      ⟨g,Finset.mem_univ _,mul_pos hpos (hp g)⟩
  refine ⟨hD,fun g => div_nonneg (mul_nonneg (hw g) (hp g).le) hD.le,?_,?_⟩
  · exact (Finset.sum_div _ _ _).symm.trans (div_self hD.ne')
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he : FuzzyModel.complierMean (c g) (m g) = y g / d g :=
    FuzzyModel.waldJump_unique (hm g).support (hm g).support
      (FuzzyModel.observed_waldJump _ _ (hm g)) ⟨_,_,hy g,hd g,hp g,rfl⟩
  rw [← (eq_div_iff (hp g).ne').mp he]
  unfold weight
  ring

end Econometrics.Causal.RegressionDiscontinuity.MultipleCutoffs
