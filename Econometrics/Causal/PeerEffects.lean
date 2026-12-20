module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Peer effects from a population reduced mean operator

The network is fixed. A linear conditional mean, or an exogenous moment
equation with a nonsingular covariate second moment, supplies the reduced
operator. The result concerns slopes after removing a common mean.
-/

@[expose] public section

open Econometrics.Identification

namespace Econometrics.Causal.PeerEffects

@[ext] structure Slopes where
  endogenous : ℝ
  own : ℝ
  contextual : ℝ

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The network rank condition that the identity, network, and squared
network matrices are linearly independent. -/
def RankCondition (G : Matrix I I ℝ) : Prop :=
  ∀ a b c : ℝ, a • (1 : Matrix I I ℝ) + b • G + c • (G * G) = 0 →
    a = 0 ∧ b = 0 ∧ c = 0

def system (G : Matrix I I ℝ) (s : Slopes) : Matrix I I ℝ :=
  1 - s.endogenous • G

def loading (G : Matrix I I ℝ) (s : Slopes) : Matrix I I ℝ :=
  s.own • (1 : Matrix I I ℝ) + s.contextual • G

private theorem system_commute (G : Matrix I I ℝ) (p q : Slopes) :
    system G p * system G q = system G q * system G p := by
  simp only [system, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  module

/-- Distinct slopes cannot generate the same reduced mean operator under the
network rank condition and noncancellation of the indirect loading. -/
theorem slopes_eq_of_reduced (G R : Matrix I I ℝ) (hRank : RankCondition G)
    {p q : Slopes} (hNoncancel : p.contextual + p.endogenous * p.own ≠ 0)
    (hp : system G p * R = loading G p) (hq : system G q * R = loading G q) : p = q := by
  have hcross : system G p * loading G q = system G q * loading G p := by
    rw [← hp, ← hq, ← mul_assoc, ← mul_assoc, system_commute G p q]
  have hpoly : (q.own - p.own) • (1 : Matrix I I ℝ) +
      (q.contextual - p.contextual - p.endogenous * q.own + q.endogenous * p.own) • G +
      (-p.endogenous * q.contextual + q.endogenous * p.contextual) • (G * G) = 0 := by
    calc
      _ = system G p * loading G q - system G q * loading G p := by
        simp only [system, loading, mul_add, sub_mul, one_mul, mul_one, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul]
        module
      _ = 0 := sub_eq_zero.mpr hcross
  obtain ⟨hOwn,hFirst,hSecond⟩ := hRank _ _ _ hpoly
  have hγ : q.own = p.own := sub_eq_zero.mp hOwn
  have hδ : q.contextual = p.contextual + (p.endogenous - q.endogenous) * p.own := by
    rw [hγ] at hFirst
    linarith [hFirst]
  have hβ : q.endogenous = p.endogenous := by
    have hz : (q.endogenous - p.endogenous) * (p.contextual + p.endogenous * p.own) = 0 := by
      rw [hδ] at hSecond
      convert hSecond using 1
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hNoncancel)
  ext
  · exact hβ.symm
  · exact hγ.symm
  · rw [hβ, sub_self, zero_mul, add_zero] at hδ
    exact hδ.symm

/-- With zero cross moments between the structural disturbance and the
covariates, the common outcome–covariate moment identifies the slopes.
`S` is the covariate second moment and `M` is the observed cross moment. -/
theorem slopes_eq_of_exogenous_crossMoment
    (G S M U V : Matrix I I ℝ) (hRank : RankCondition G) (hS : IsUnit S)
    {p q : Slopes} (hNoncancel : p.contextual + p.endogenous * p.own ≠ 0)
    (hp : system G p * M = loading G p * S + U)
    (hq : system G q * M = loading G q * S + V) (hU : U = 0) (hV : V = 0) : p = q := by
  obtain ⟨u, rfl⟩ := hS
  let R : Matrix I I ℝ := M * (↑(u⁻¹) : Matrix I I ℝ)
  have hreduce (s : Slopes) (hs : system G s * M = loading G s * (u : Matrix I I ℝ)) :
      system G s * R = loading G s := by
    unfold R
    rw [← mul_assoc, hs, mul_assoc, Units.mul_inv, mul_one]
  rw [hU,add_zero] at hp
  rw [hV,add_zero] at hq
  exact slopes_eq_of_reduced G R hRank hNoncancel (hreduce p hp) (hreduce q hq)

/-- A parameter and its population reduced mean operator. -/
structure Model (I : Type*) where
  slopes : Slopes
  reduced : Matrix I I ℝ

namespace Model

def Admissible (G : Matrix I I ℝ) (m : Model I) : Prop :=
  IsUnit (system G m.slopes) ∧
    m.slopes.contextual + m.slopes.endogenous * m.slopes.own ≠ 0 ∧
    system G m.slopes * m.reduced = loading G m.slopes

theorem pointIdentified_slopes (G : Matrix I I ℝ) (hRank : RankCondition G)
    (m : Model I) (hm : m.Admissible G) :
    PointIdentified (Admissible G) (fun z : Model I => z.reduced)
      (fun z => z.slopes) m.reduced := by
  refine pointIdentified_of_constant m hm rfl (t := m.slopes) ?_
  intro z hz hR
  exact (slopes_eq_of_reduced G m.reduced hRank hm.2.1 hm.2.2
    (hR ▸ hz.2.2)).symm

/-- An exogenous second-moment equation with a nonsingular regressor second
moment determines the reduced slope. -/
theorem reduced_eq_of_secondMoment (a b : Model I) (S : Matrix I I ℝ)
    (hS : IsUnit S) (h : a.reduced * S = b.reduced * S) : a.reduced = b.reduced :=
  hS.mul_right_cancel h

theorem pointIdentified_slopes_of_secondMoment (G S : Matrix I I ℝ)
    (hRank : RankCondition G) (hS : IsUnit S) (m : Model I) (hm : m.Admissible G) :
    PointIdentified (Admissible G) (fun z : Model I => z.reduced * S)
      (fun z => z.slopes) (m.reduced * S) := by
  refine pointIdentified_of_constant m hm rfl (t := m.slopes) ?_
  intro z hz hR
  have he := reduced_eq_of_secondMoment z m S hS hR
  exact (slopes_eq_of_reduced G m.reduced hRank hm.2.1 hm.2.2 (he ▸ hz.2.2)).symm

end Model
end Econometrics.Causal.PeerEffects
