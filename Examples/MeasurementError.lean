module

public import Econometrics.Estimation.MeasurementError
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Fin.VecNotation

/-! An equiprobable four-state model for attenuation and repeated-measurement recovery. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Econometrics.Examples.MeasurementError

open Econometrics.Estimation.MeasurementError

local instance : MeasurableSpace (Fin 4) := ⊤
local instance : DiscreteMeasurableSpace (Fin 4) := ⟨fun _ => trivial⟩

noncomputable def law : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure law := ⟨by
  simp [law, Measure.smul_apply, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

def regressor : Fin 4 → ℝ := ![1, 1, -1, -1]
def firstError : Fin 4 → ℝ := ![1, -1, 1, -1]
def secondError : Fin 4 → ℝ := ![1, -1, -1, 1]

noncomputable def model : RepeatedMeasurements (Fin 4) where
  law := law
  probability := inferInstance
  intercept := 5
  slope := 2
  regressor := regressor
  firstError := firstError
  secondError := secondError
  residual := 0

private theorem integral_law (f : Fin 4 → ℝ) :
    (∫ i, f i ∂law) = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [law, integral_smul_measure, integral_count]
  norm_num [Fin.sum_univ_four, ENNReal.toReal_div]
  ring

private theorem covariance_law (f g : Fin 4 → ℝ) :
    cov[f, g; law] = (f 0 * g 0 + f 1 * g 1 + f 2 * g 2 + f 3 * g 3) / 4 -
      ((f 0 + f 1 + f 2 + f 3) / 4) * ((g 0 + g 1 + g 2 + g 3) / 4) := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [integral_law, Pi.mul_apply]

private theorem regressor_variance : Var[regressor; law] = 1 := by
  rw [← covariance_self (MemLp.of_discrete (f := regressor) (μ := law) (p := 2)).aemeasurable,
    covariance_law]
  norm_num [regressor, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem firstError_variance : Var[firstError; law] = 1 := by
  rw [← covariance_self (MemLp.of_discrete (f := firstError) (μ := law) (p := 2)).aemeasurable,
    covariance_law]
  norm_num [firstError, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem model_admissible : model.Admissible := by
  let := model.probability
  refine ⟨MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_6 =>
    change 0 < Var[regressor; law]
    rw [regressor_variance]
    norm_num
  all_goals norm_num [model, covariance_law, regressor, firstError, secondError,
    Matrix.cons_val_zero, Matrix.cons_val_succ]

/-- The single noisy regressor gives slope one even though the structural slope is two. -/
theorem attenuated :
    populationSlope law (outcome 5 2 regressor 0) (regressor + firstError) = 1 := by
  rw [populationSlope_eq_reliability_mul (μ := law) (X := regressor) (U := firstError) (ε := 0)
    MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete
    ((covariance_comm _ _).trans model_admissible.first_regressor)
    model_admissible.residual_regressor (covariance_const_left 0),
    regressor_variance, firstError_variance]
  norm_num

theorem recovered : model.observe.1 / model.observe.2 = 2 :=
  model.observe_ratio model_admissible

theorem observed_covariances : model.observe = (2, 1) := by
  have h := model_admissible
  have hcross : model.observe.2 = 1 := by
    change cov[regressor + firstError, regressor + secondError; law] = 1
    rw [covariance_measurements_eq_variance (μ := law) (X := regressor) (U := firstError)
      (V := secondError) h.regressor_memLp h.firstError_memLp h.secondError_memLp
      h.regressor_second h.first_regressor h.first_second,
      regressor_variance]
  have houtcome := recovered
  rw [hcross, div_one] at houtcome
  exact Prod.ext houtcome hcross

theorem identified :
    Identification.PointIdentified (M := RepeatedMeasurements (Fin 4))
      RepeatedMeasurements.Admissible RepeatedMeasurements.observe
      RepeatedMeasurements.slope model.observe :=
  model.pointIdentified model_admissible

/-- If the second measurement repeats the first error, the same four states give a
ratio of one. The measurement-error covariance is one even though each error is
orthogonal to the latent regressor. -/
theorem correlatedErrors :
    cov[firstError, firstError; law] = 1 ∧
    cov[outcome 5 2 regressor 0, regressor + firstError; law] /
      cov[regressor + firstError, regressor + firstError; law] = 1 := by
  refine ⟨(covariance_self
    (MemLp.of_discrete (f := firstError) (μ := law) (p := 2)).aemeasurable).trans
    firstError_variance, ?_⟩
  rw [covariance_self (MemLp.of_discrete (f := regressor + firstError) (μ := law) (p := 2)).aemeasurable]
  exact attenuated

end Econometrics.Examples.MeasurementError
