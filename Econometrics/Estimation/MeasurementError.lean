module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Probability.Moments.Variance

/-!
# Population slopes with measurement error

The population slope with an intercept is the ratio of centered moments. Orthogonality
conditions on the latent regressor, measurement errors, and structural residual give
attenuation with one measurement and recovery with two.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Econometrics.Estimation.MeasurementError

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The population slope of outcome `Y` on regressor `X` with an intercept.
The slope has its regression interpretation when the second moments exist and
the regressor variance is positive. -/
noncomputable def populationSlope (μ : Measure Ω) (Y X : Ω → ℝ) : ℝ :=
  cov[Y, X; μ] / Var[X; μ]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X U V ε : Ω → ℝ}

/-- The structural outcome with intercept `α`, slope `β`, and residual `ε`. -/
def outcome (α β : ℝ) (X ε : Ω → ℝ) : Ω → ℝ :=
  fun ω => α + (β • X + ε) ω

theorem covariance_outcome_measurement {α β : ℝ} (hX : MemLp X 2 μ)
    (hU : MemLp U 2 μ) (hε : MemLp ε 2 μ) :
    cov[outcome α β X ε, X + U; μ] =
      β * (Var[X; μ] + cov[X, U; μ]) + cov[ε, X; μ] + cov[ε, U; μ] := by
  unfold outcome
  rw [covariance_const_add_left ((hX.const_smul β).add hε |>.integrable (by simp)),
    covariance_add_left (hX.const_smul β) hε (hX.add hU), covariance_smul_left,
    covariance_add_right hX hX hU, covariance_add_right hε hX hU,
    covariance_self hX.aemeasurable]
  ring

theorem variance_measurement (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) :
    Var[X + U; μ] = Var[X; μ] + 2 * cov[X, U; μ] + Var[U; μ] := by
  rw [← covariance_self (hX.add hU).aemeasurable, covariance_add_left hX hU (hX.add hU),
    covariance_add_right hX hX hU, covariance_add_right hU hX hU,
    covariance_self hX.aemeasurable, covariance_self hU.aemeasurable, covariance_comm U X]
  ring

/-- The one-measurement covariance ratio factors into the structural slope and the
reliability ratio. The regression interpretation requires positive observed variance. -/
theorem populationSlope_eq_reliability_mul {α β : ℝ} (hX : MemLp X 2 μ)
    (hU : MemLp U 2 μ) (hε : MemLp ε 2 μ)
    (hXU : cov[X, U; μ] = 0) (hεX : cov[ε, X; μ] = 0) (hεU : cov[ε, U; μ] = 0) :
    populationSlope μ (outcome α β X ε) (X + U) =
      β * (Var[X; μ] / (Var[X; μ] + Var[U; μ])) := by
  unfold populationSlope
  rw [covariance_outcome_measurement hX hU hε, variance_measurement hX hU, hXU, hεX, hεU]
  simp [mul_div_assoc]

/-- With positive observed variance, classical measurement error attenuates the slope
in absolute value. -/
theorem populationSlope_attenuation {α β : ℝ} (hX : MemLp X 2 μ)
    (hU : MemLp U 2 μ) (hε : MemLp ε 2 μ)
    (hXU : cov[X, U; μ] = 0) (hεX : cov[ε, X; μ] = 0) (hεU : cov[ε, U; μ] = 0)
    (hvar : 0 < Var[X + U; μ]) :
    |populationSlope μ (outcome α β X ε) (X + U)| ≤ |β| := by
  rw [variance_measurement hX hU, hXU, mul_zero, add_zero] at hvar
  rw [populationSlope_eq_reliability_mul hX hU hε hXU hεX hεU, abs_mul,
    abs_of_nonneg (div_nonneg (variance_nonneg X μ) hvar.le)]
  exact mul_le_of_le_one_right (abs_nonneg β)
    ((div_le_one hvar).mpr (le_add_of_nonneg_right (variance_nonneg U μ)))

theorem covariance_measurements (hX : MemLp X 2 μ) (hU : MemLp U 2 μ)
    (hV : MemLp V 2 μ) :
    cov[X + U, X + V; μ] = Var[X; μ] + cov[X, V; μ] + cov[U, X; μ] + cov[U, V; μ] := by
  rw [covariance_add_left hX hU (hX.add hV), covariance_add_right hX hX hV,
    covariance_add_right hU hX hV, covariance_self hX.aemeasurable]
  ring

/-- Orthogonality of the measurement errors leaves the latent variance in the
cross-measurement covariance. -/
theorem covariance_measurements_eq_variance (hX : MemLp X 2 μ) (hU : MemLp U 2 μ)
    (hV : MemLp V 2 μ) (hXV : cov[X, V; μ] = 0) (hUX : cov[U, X; μ] = 0)
    (hUV : cov[U, V; μ] = 0) :
    cov[X + U, X + V; μ] = Var[X; μ] := by
  rw [covariance_measurements hX hU hV, hXV, hUX, hUV]
  simp

/-- The second measurement instruments the first when the indicated covariances vanish. -/
theorem repeatedMeasurement_ratio {α β : ℝ} (hX : MemLp X 2 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hε : MemLp ε 2 μ)
    (hXV : cov[X, V; μ] = 0) (hUX : cov[U, X; μ] = 0) (hUV : cov[U, V; μ] = 0)
    (hεX : cov[ε, X; μ] = 0) (hεV : cov[ε, V; μ] = 0) (hvar : 0 < Var[X; μ]) :
    cov[outcome α β X ε, X + V; μ] / cov[X + U, X + V; μ] = β := by
  rw [covariance_outcome_measurement hX hV hε,
    covariance_measurements_eq_variance hX hU hV hXV hUX hUV, hXV, hεX, hεV]
  simp [hvar.ne']

/-- A structural model for two measurements of one latent regressor. The observation
uses only the covariances of observed variables. -/
structure RepeatedMeasurements (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  intercept : ℝ
  slope : ℝ
  regressor : Ω → ℝ
  firstError : Ω → ℝ
  secondError : Ω → ℝ
  residual : Ω → ℝ

namespace RepeatedMeasurements

/-- Outcome–second-measurement and first–second-measurement covariances, in that order. -/
noncomputable def observe (m : RepeatedMeasurements Ω) : ℝ × ℝ :=
  (cov[outcome m.intercept m.slope m.regressor m.residual, m.regressor + m.secondError; m.law],
    cov[m.regressor + m.firstError, m.regressor + m.secondError; m.law])

/-- Moment and relevance conditions for recovery by the repeated-measurement ratio. -/
structure Admissible (m : RepeatedMeasurements Ω) : Prop where
  regressor_memLp : MemLp m.regressor 2 m.law
  firstError_memLp : MemLp m.firstError 2 m.law
  secondError_memLp : MemLp m.secondError 2 m.law
  residual_memLp : MemLp m.residual 2 m.law
  regressor_second : cov[m.regressor, m.secondError; m.law] = 0
  first_regressor : cov[m.firstError, m.regressor; m.law] = 0
  first_second : cov[m.firstError, m.secondError; m.law] = 0
  residual_regressor : cov[m.residual, m.regressor; m.law] = 0
  residual_second : cov[m.residual, m.secondError; m.law] = 0
  regressor_variance : 0 < Var[m.regressor; m.law]

theorem observe_ratio {m : RepeatedMeasurements Ω} (hm : m.Admissible) :
    m.observe.1 / m.observe.2 = m.slope := by
  let := m.probability
  exact repeatedMeasurement_ratio hm.regressor_memLp hm.firstError_memLp hm.secondError_memLp
    hm.residual_memLp hm.regressor_second hm.first_regressor hm.first_second
    hm.residual_regressor hm.residual_second hm.regressor_variance

/-- Every admissible model in the data fiber has the same slope. -/
theorem pointIdentified (m : RepeatedMeasurements Ω) (hm : m.Admissible) :
    Identification.PointIdentified (M := RepeatedMeasurements Ω) Admissible observe slope m.observe :=
  Identification.pointIdentified_of_constant (M := RepeatedMeasurements Ω)
    (t := m.observe.1 / m.observe.2)
    m hm rfl fun _ h hobs =>
    (observe_ratio h).symm.trans (congrArg (fun p : ℝ × ℝ => p.1 / p.2) hobs)

end RepeatedMeasurements
end Econometrics.Estimation.MeasurementError
