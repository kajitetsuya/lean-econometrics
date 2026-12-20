module

public import Econometrics.Causal.DistributionalIV
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Wald identity from distributional IV cells -/

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Econometrics.Causal.DistributionalIV

variable (e : Design) (m : Population ℝ)

/-- Collapse the distribution table to the existing binary LATE moments. -/
def moments (P : Table ℝ) : BinaryLATE.ObservedMoments where
  assignmentMass z := e.law.real {z}
  receiptMoment z := (P z true).real univ
  outcomeMoment z := (∫ y, y ∂P z false) + (∫ y, y ∂P z true)

theorem design_pos (z : Bool) : 0 < e.law.real {z} := by
  have := e.prob
  exact ENNReal.toReal_pos (e.support z) (measure_ne_top _ _)

theorem receiptMean_eq (z : Bool) :
    (moments e (observe e m)).receiptMean z = (arm e (observe e m) z true).real univ := by
  rw [arm, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
  simp only [BinaryLATE.ObservedMoments.receiptMean, moments, measureReal_def, div_eq_mul_inv]
  ring

theorem moment_firstStage :
    (moments e (observe e m)).firstStage = m.share := by
  rw [BinaryLATE.ObservedMoments.firstStage, receiptMean_eq, receiptMean_eq, ← firstStage_eq e m]
  rfl

theorem mean_eq (z : Bool) :
    (moments e (observe e m)).outcomeMean z =
      (∫ y, y ∂cell m z false) + (∫ y, y ∂cell m z true) := by
  have hp := (design_pos e z).ne'
  rw [measureReal_def] at hp
  simp only [BinaryLATE.ObservedMoments.outcomeMean, moments, observe, integral_smul_measure,
    smul_eq_mul, measureReal_def]
  rw [← mul_add, mul_div_cancel_left₀ _ hp]

/-- Integrability is required only for the mean result. -/
theorem moment_reducedForm (hf : ∀ d, Integrable id (m.fixed d))
    (hg : ∀ d, Integrable id (marginal m d)) :
    (moments e (observe e m)).reducedForm =
      m.share * ((∫ y, y ∂m.pair.snd) - ∫ y, y ∂m.pair.fst) := by
  have hi (d : Bool) : (∫ y, y ∂cell m d d) =
      (∫ y, y ∂m.fixed d) + m.share * (∫ y, y ∂marginal m d) := by
    change (∫ y, id y ∂cell m d d) = _
    rw [cell, ite_eq_left rfl, integral_add_measure (hf d)
      ((hg d).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      ENNReal.toReal_ofReal m.nonneg, smul_eq_mul]
    rfl
  rw [BinaryLATE.ObservedMoments.reducedForm, mean_eq, mean_eq, hi, hi]
  simp only [cell, marginal, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  ring

/-- The ratio of observable contrasts equals the expectation of individual
gains in the complier population. -/
theorem wald_eq_mean_gain (hp : 0 < m.share) (hf : ∀ d, Integrable id (m.fixed d))
    (hg : ∀ d, Integrable id (marginal m d)) :
    (moments e (observe e m)).wald =
      ∫ z, individualTreatmentEffect Prod.fst Prod.snd z ∂m.pair := by
  have h₁ : Integrable Prod.snd m.pair :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (hg true)
  have h₀ : Integrable Prod.fst m.pair :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hg false)
  rw [BinaryLATE.ObservedMoments.wald, moment_reducedForm e m hf hg, moment_firstStage,
    mul_div_cancel_left₀ _ hp.ne']
  simp only [individualTreatmentEffect, integral_sub h₁ h₀]
  exact congrArg₂ (· - ·)
    (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable)
    (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable)

end Econometrics.Causal.DistributionalIV
