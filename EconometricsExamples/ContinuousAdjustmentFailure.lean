module

public import EconometricsExamples.ContinuousAdjustmentLaw
public import Econometrics.Causal.MeanAdjustment
public import Econometrics.Identification.IdentifiedSet

/-! # Failure of positivity with a continuous covariate

Even deterministic potential outcomes can have the same observations and distinct ATEs.
-/
@[expose] public section

open MeasureTheory Set Econometrics.Causal.MeanAdjustment Econometrics.Identification
noncomputable section
namespace Econometrics.Examples.ContinuousAdjustment.NoOverlap

def threshold (x : ℝ) : Bool := if 1/2 < x then true else false

def treatment := threshold ∘ X

theorem threshold_meas : Measurable threshold :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem treatment_meas : Measurable treatment := threshold_meas.comp X_meas

/-- The true-arm propensity is the zero-one treatment threshold. -/
theorem propensity :
    Version μ X (selected treatment true) (selected threshold true) := by
  have hm : Measurable (selected threshold true) :=
    Measurable.ite (threshold_meas (measurableSet_singleton _)) measurable_const measurable_const
  refine ⟨hm, Integrable.of_mem_Icc 0 1 hm.aemeasurable ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun x => ?_
    unfold selected
    split <;> simp
  · intro s hs
    rw [setIntegral_map hs hm.aestronglyMeasurable X_meas.aemeasurable]
    rfl

theorem missing_half : (μ.map X).real {x | selected threshold true x = 0} = 1/2 := by
  have he : {x | selected threshold true x = 0} = Iic (1/2 : ℝ) := by
    ext x
    simp [selected, threshold]
  rw [X_law, he, uniform_cdf (by norm_num)]

theorem no_overlap : ¬ (∀ᵐ x ∂μ.map X, 0 < selected threshold true x) := by
  intro hp
  have he := ae_iff.mp (hp.mono fun _ h => h.ne')
  have h : (μ.map X) {x | selected threshold true x = 0} = 0 := by simpa using he
  have hr := missing_half
  rw [measureReal_def, h] at hr
  norm_num at hr

abbrev Response := Bool → ℝ → ℝ

def admissible (v : Response) := ∀ a, Measurable (v a) ∧ Integrable (v a) (μ.map X)

def observed (v : Response) :=
  μ.map fun ω => ((X ω, treatment ω), v (treatment ω) (X ω))

def target (v : Response) :=
  (∫ ω, v true (X ω) ∂μ) - (∫ ω, v false (X ω) ∂μ)

/-- With b = true, treatment would help precisely those who never receive it. -/
def response (b : Bool) : Response :=
  fun a => if b && a then (Iic (1/2 : ℝ)).indicator (fun _ => (1:ℝ)) else fun _ => 0

theorem feasible (b : Bool) : admissible (response b) := by
  intro a
  unfold response
  split
  · exact ⟨measurable_const.indicator measurableSet_Iic,
      (integrable_const _).indicator measurableSet_Iic⟩
  · exact ⟨measurable_const, integrable_const _⟩

theorem same_observed : observed (response true) = observed (response false) := by
  have he (x : ℝ) : response true (threshold x) x = response false (threshold x) x := by
    by_cases h : 1/2 < x
    · rw [threshold, ite_eq_left h]
      change (Iic (1/2 : ℝ)).indicator (fun _ => (1:ℝ)) x = 0
      exact indicator_of_notMem (show x ∉ Iic (1/2 : ℝ) from h.not_ge) (fun _ => (1 : ℝ))
    · rw [threshold, ite_eq_right h]
      rfl
  unfold observed
  exact Measure.map_congr (Filter.Eventually.of_forall fun ω => by simp only [treatment, Function.comp_apply, he])

theorem target_zero : target (response false) = 0 := by simp [target, response]

theorem target_half : target (response true) = 1/2 := by
  rw [target, ← integral_map X_meas.aemeasurable (feasible true true).1.aestronglyMeasurable,
    X_law]
  have h : response true true = (Iic (1/2 : ℝ)).indicator (1 : ℝ → ℝ) := rfl
  rw [h, integral_indicator_one measurableSet_Iic, uniform_cdf (by norm_num)]
  simp [response]

theorem ate_not_identified : ¬ PointIdentified admissible observed target
    (observed (response false)) := by
  refine not_pointIdentified_of_ne _ _ (feasible false) rfl (feasible true) same_observed ?_
  rw [target_zero, target_half]
  norm_num

#print axioms missing_half
#print axioms no_overlap
#print axioms ate_not_identified

end Econometrics.Examples.ContinuousAdjustment.NoOverlap
