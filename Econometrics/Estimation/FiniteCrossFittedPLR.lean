module

public import Econometrics.Estimation.FiniteFoldLearners
public import Econometrics.Inference.ExactScoreRecovery
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A finite cross-fitted partially linear example

Treatment is independently randomized with signs −1 and 1. The unknown common
outcome regression is learned on the opposite fold by the training midrange.
Both support endpoints appear with probability tending to one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open Econometrics.Statistics Econometrics.Estimation.ScoreRecovery
open scoped Topology ProbabilityTheory

namespace Econometrics.Estimation.CrossFitted

/-- A signed binary variable. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- A fair binary sampling law. -/
noncomputable def fair : Measure Bool := bernoulliMeasure true false ⟨1/2, by norm_num⟩

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

theorem fair_singleton (b : Bool) : fair {b} = 1 / 2 := by
  classical
  have hr : fair.real {b} = 1 / 2 := by
    unfold fair
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
    cases b <;> norm_num
  rw [← ofReal_measureReal (measure_ne_top fair {b}), hr]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
  norm_num

theorem integral_sign : (∫ b, sign b ∂fair) = 0 := by
  norm_num [fair, sign, integral_bernoulliMeasure]

theorem sign_sq (b : Bool) : (sign b)^2 = 1 := by cases b <;> norm_num [sign]

/-- The held-out score uses a data-fitted intercept and the randomized treatment sign. -/
noncomputable def learnedLocationScore {Ω : Type*}
    (treatment : ℕ → Ω → ℝ) (outcome : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  let m := midrange (fun i => outcome (trainingIndex n (firstHalf n k) i) ω)
  treatment k ω * (outcome k ω - m)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under the explicit product law, the fitted outcome nuisance is recovered
off the event that a support endpoint is missing in either training fold. -/
theorem learnedLocationScore_coverage (obs : ℕ → Ω → Bool × Bool)
    (hm : ∀ k, Measurable (obs k)) (hi : iIndepFun obs μ)
    (hl : ∀ k, HasLaw (obs k) (fair.prod fair) μ) (intercept c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | 0 ∈ scoreConfidenceSet
      (learnedLocationScore (fun k ω => sign (obs k ω).1)
        (fun k ω => intercept + sign (obs k ω).2)) c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let cell (b : Bool) : Set (Bool × Bool) := Set.univ ×ˢ {b}
  let bad (n : ℕ) := {ω | ∃ fold : Bool, ∃ b, ∀ j,
      obs (trainingIndex n fold j) ω ∉ cell b}
  have hCell (b : Bool) : MeasurableSet (cell b) := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hPos (b : Bool) : 0 < (fair.prod fair) (cell b) := by
    rw [show cell b = Set.univ ×ˢ {b} from rfl, Measure.prod_prod, measure_univ, one_mul, fair_singleton]
    norm_num
  have hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0) :=
    tendsto_absentInEitherFold obs hi hm hl cell hCell hPos
  let oracle (z : Bool × Bool) : ℝ := sign z.1 * sign z.2
  let Y (k : ℕ) (ω : Ω) := oracle (obs k ω)
  let fitted := learnedLocationScore (fun k ω => sign (obs k ω).1)
        (fun k ω => intercept + sign (obs k ω).2)
  have hM : Measurable oracle := measurable_of_finite _
  have hMeasY (k : ℕ) : Measurable (Y k) := hM.comp (hm k)
  have hLearned (n k : ℕ) : Measurable (fun ω => fitted n ω k) := by
    let observed (ω : Ω) : (Bool × Bool) × (Fin (n/2) → Bool × Bool) :=
      (obs k ω, fun i => obs (trainingIndex n (firstHalf n k) i) ω)
    have hObs : Measurable observed :=
      (hm k).prodMk (Measurable.of_eval (fun i => hm (trainingIndex n (firstHalf n k) i)))
    let compute (p : (Bool × Bool) × (Fin (n/2) → Bool × Bool)) : ℝ :=
      sign p.1.1 * (intercept + sign p.1.2 - midrange (fun j => intercept + sign (p.2 j).2))
    exact (measurable_of_finite compute).comp hObs
  have hfit (n : ℕ) (ω : Ω) (hgood : ω ∉ bad n) (k : ℕ) (_ : k < n) : fitted n ω k = Y k ω := by
    let rows (i : Fin (n/2)) := obs (trainingIndex n (firstHalf n k) i) ω
    have present (b : Bool) : ∃ i, (rows i).2 = b := by
      by_contra! h
      exact hgood ⟨firstHalf n k, b, fun i => by simpa [cell,rows] using h i⟩
    have ht : midrange (fun i => intercept + sign (rows i).2) =
        ((intercept - 1) + (intercept + 1)) / 2 := by
      apply midrange_eq_of_endpoints
      · intro i
        constructor <;> cases (rows i).2 <;> norm_num [sign] 
        all_goals linarith
      · obtain ⟨i, hi⟩ := present false
        exact ⟨i, by simp [hi, sign, sub_eq_add_neg]⟩
      · obtain ⟨j, hj⟩ := present true
        exact ⟨j, by simp [hj, sign]⟩
    change sign (obs k ω).1 * (intercept + sign (obs k ω).2 -
      midrange (fun i => intercept + sign (rows i).2)) = _
    rw [ht]
    unfold Y oracle
    ring
  have hLaw (k : ℕ) : HasLaw (Y k) ((fair.prod fair).map oracle) μ :=
    (⟨hM.aemeasurable, rfl⟩ : HasLaw oracle ((fair.prod fair).map oracle) (fair.prod fair)).comp (hl k)
  have hMean : (∫ ω, Y 0 ω ∂μ) = 0 := by
    have he := (hl 0).integral_comp (f := oracle) hM.aestronglyMeasurable
    change (∫ ω, Y 0 ω ∂μ) = _ at he
    rw [he]
    unfold oracle
    rw [integral_prod_mul, integral_sign, zero_mul]
  have hSq (ω : Ω) : Y 0 ω ^ 2 = 1 := by unfold Y oracle; rw [mul_pow, sign_sq, sign_sq, mul_one]
  have hV : Var[Y 0; μ] = (1 : ℝ)^2 := by
    rw [variance_eq_integral (hMeasY 0).aemeasurable, hMean]
    simp [hSq]
  have hLp : MemLp (Y 0) 2 μ := MemLp.of_bound (hMeasY 0).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      have h := hSq ω
      rw [Real.norm_eq_abs]
      exact (sq_le_one_iff_abs_le_one _).mp h.le)
  exact scoreConfidenceSet_coverage fitted Y hLearned hMeasY
    (hi.comp (fun _ => oracle) (fun _ => hM)) (fun k => (hLaw k).identDistrib (hLaw 0))
    hLp 0 hMean 1 zero_lt_one hV bad hBad hfit c hc

end Econometrics.Estimation.CrossFitted
