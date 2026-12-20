module

public import Econometrics.Causal.DistributionalEffects
public import Econometrics.Causal.BinaryLATE
public import Econometrics.Identification.Composition
public import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Binary encouragement with distribution-valued observations

Use principal strata to encode monotonicity and exclusion. A never-taker always
contributes the same untreated outcome, an always-taker the same treated outcome.
A complier contributes the coordinate selected by the encouragement. Outcomes
that are never observed for noncompliers can be discarded. Randomization uses
the same population in both encouragement arms.
-/

@[expose] public section

open MeasureTheory Set Econometrics.Identification
open scoped ENNReal
noncomputable section
namespace Econometrics.Causal.DistributionalIV

/-- Joint cells indexed first by encouragement, then by actual receipt. -/
abbrev Table (Y : Type*) [MeasurableSpace Y] := Bool → Bool → Measure Y

/-- The two noncomplier sublaws include the probabilities of the respective strata.
The pair law is conditional on compliance. At zero share it is an arbitrary placeholder. -/
structure Population (Y : Type*) [MeasurableSpace Y] where
  fixed : Bool → Measure Y
  finite : ∀ d, IsFiniteMeasure (fixed d)
  share : ℝ
  nonneg : 0 ≤ share
  total : (fixed false).real univ + (fixed true).real univ + share = 1
  pair : Measure (Y × Y)
  prob : IsProbabilityMeasure pair

variable {Y : Type*} [MeasurableSpace Y]

/-- The design is fixed throughout an experiment. -/
structure Design where
  law : Measure Bool
  prob : IsProbabilityMeasure law
  support : ∀ z : Bool, law {z} ≠ 0

variable (e : Design) (m : Population Y)

def marginal (d : Bool) : Measure Y := if d then m.pair.snd else m.pair.fst

theorem marginal_prob (d : Bool) : IsProbabilityMeasure (marginal m d) := by
  have := m.prob
  cases d <;> simp only [marginal, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- Conditional on assignment z, compliers contribute only to receipt cell z. -/
def cell (z d : Bool) : Measure Y :=
  if z = d then m.fixed d + ENNReal.ofReal m.share • marginal m d else m.fixed d

/-- P(Z=z, D=d, Y∈·) under independent assignment. -/
def observe : Table Y := fun z d => e.law {z} • cell m z d

/-- Remove the assignment probability from each joint cell. -/
def arm (P : Table Y) (z d : Bool) : Measure Y := (e.law {z})⁻¹ • P z d

theorem arm_observe (z d : Bool) : arm e (observe e m) z d = cell m z d := by
  have := e.prob
  rw [arm, observe, smul_smul, ENNReal.inv_mul_cancel (e.support z) (measure_ne_top _ _), one_smul]

/-- The diagonal cell adds the corresponding complier subdistribution. -/
theorem diagonal (d : Bool) (s : Set Y) :
    (arm e (observe e m) d d).real s =
      (m.fixed d).real s + m.share * (marginal m d).real s := by
  have := m.finite d
  have := marginal_prob m d
  rw [arm_observe, cell, ite_eq_left rfl, measureReal_add_apply (measure_ne_top _ _)
    (by rw [Measure.smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal m.nonneg]

theorem off_diagonal (d : Bool) :
    arm e (observe e m) (!d) d = m.fixed d := by
  rw [arm_observe]
  cases d <;> simp [cell]

/-- Both conditional rows have mass one. -/
theorem row_total (z : Bool) :
    (arm e (observe e m) z false).real univ +
      (arm e (observe e m) z true).real univ = 1 := by
  have h (d : Bool) : (marginal m d).real univ = 1 := by
    have := marginal_prob m d
    simp [measureReal_def]
  have h₀ : arm e (observe e m) true false = m.fixed false := off_diagonal e m false
  have h₁ : arm e (observe e m) false true = m.fixed true := off_diagonal e m true
  cases z
  · rw [diagonal, h, h₁, mul_one]; linarith [m.total]
  · rw [diagonal, h, h₀, mul_one]; linarith [m.total]

/-- For untreated outcomes the contrast reverses the encouragement order. -/
def contrast (P : Table Y) (d : Bool) (s : Set Y) : ℝ :=
  (arm e P d d).real s - (arm e P (!d) d).real s

def firstStage (P : Table Y) : ℝ := contrast e P true univ

theorem contrast_eq (d : Bool) (s : Set Y) :
    contrast e (observe e m) d s = m.share * (marginal m d).real s := by
  rw [contrast, diagonal, off_diagonal]
  ring

theorem firstStage_eq : firstStage e (observe e m) = m.share := by
  have := marginal_prob m true
  rw [firstStage, contrast_eq]
  simp [measureReal_def]

/-- Subtract the common noncomplier component before normalizing. -/
def subLaw (P : Table Y) (d : Bool) : Measure Y := arm e P d d - arm e P (!d) d

theorem subLaw_eq (d : Bool) :
    subLaw e (observe e m) d = ENNReal.ofReal m.share • marginal m d := by
  have := m.finite d
  rw [subLaw, off_diagonal, arm_observe, cell, ite_eq_left rfl, add_comm,
    Measure.add_sub_cancel]

/-- Observable formula, interpreted as a probability law at feasible observations
with a positive first stage. -/
def recovered (P : Table Y) (d : Bool) : Measure Y :=
  (ENNReal.ofReal (firstStage e P))⁻¹ • subLaw e P d

theorem recover (h : 0 < m.share) (d : Bool) : recovered e (observe e m) d = marginal m d := by
  rw [recovered, subLaw_eq, firstStage_eq, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top, one_smul]

theorem event_formula (h : 0 < m.share) (d : Bool) (s : Set Y) :
    (marginal m d).real s = contrast e (observe e m) d s / firstStage e (observe e m) := by
  rw [contrast_eq, firstStage_eq, mul_div_cancel_left₀ _ h.ne']

theorem pointIdentified_marginal (h : 0 < m.share) (d : Bool) :
    PointIdentified (fun n : Population Y => 0 < n.share) (observe e)
      (fun n => marginal n d) (observe e m) := by
  apply pointIdentified_of_constant (t := recovered e (observe e m) d) m h rfl
  intro n hn he
  rw [← recover e n hn, he]

end Econometrics.Causal.DistributionalIV
