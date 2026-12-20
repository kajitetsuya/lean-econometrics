module

public import Econometrics.Causal.DoublyRobust
public import Econometrics.Estimation.FiniteFoldLearners
public import Econometrics.Inference.ExactScoreRecovery
public import Econometrics.Estimation.FiniteCrossFittedPLR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross-fitted augmented treatment scores
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open Econometrics.Causal.AdjustmentModel
open Econometrics.Estimation.ScoreRecovery
open scoped Topology BigOperators ENNReal

namespace Econometrics.Estimation.CrossFitted

variable {Ω : Type*}

/-- The arm-score error has a regression-error term and a propensity-error term. -/
theorem drScore_sub_of_arm {X Y : Type*} (v : Y → ℝ) (e p m r : X → ℝ)
    (a : Bool) (x : X) (y : Y) (he : e x ≠ 0) (hp : p x ≠ 0) :
    drScore v e m a x a y - drScore v p r a x a y =
      (m x - r x) * (1 - (e x)⁻¹) +
        (v y - r x) * (p x - e x) / (e x * p x) := by
  simp only [drScore, ite_true]
  field_simp
  ring

/-- Bounded propensities control the held-out arm-score perturbation pointwise. -/
theorem abs_drScore_sub_le {X Y : Type*} (v : Y → ℝ) (e p m r : X → ℝ)
    (a A : Bool) (x : X) (y : Y) (η : ℝ)
    (hη : 0 < η) (he : η ≤ e x) (hp : η ≤ p x) :
    |drScore v e m a x A y - drScore v p r a x A y| ≤
      (1 + η⁻¹) * |m x - r x| + |v y - r x| * |p x - e x| / (η ^ 2) := by
  have he₀ : 0 < e x := hη.trans_le he
  have hp₀ : 0 < p x := hη.trans_le hp
  have hi : (e x)⁻¹ ≤ η⁻¹ := (inv_le_inv₀ he₀ hη).2 he
  have hde : 0 < e x * p x := mul_pos he₀ hp₀
  have hd : η ^ 2 ≤ e x * p x := by
    rw [pow_two]
    gcongr
  have hh : 0 ≤ |v y - r x| * |p x - e x| / η ^ 2 := by positivity
  by_cases h : A = a
  · subst A
    rw [drScore_sub_of_arm v e p m r a x y he₀.ne' hp₀.ne']
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm (1 + η⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_sub_le 1 0 (e x)⁻¹).trans (by
        simp only [sub_zero, abs_one, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr he₀)]
        gcongr)
    · simp only [abs_div, abs_mul, abs_of_pos hde]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hη) hd
  · simp only [drScore, ite_eq_right h, add_zero]
    have hl : |m x - r x| ≤ (1 + η⁻¹) * |m x - r x| := by
      calc
        _ = 1 * |m x - r x| := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [inv_nonneg.mpr hη.le]) (abs_nonneg _)
    linarith

/-- A product-rate bias bound for each finite covariate stratum. -/
theorem abs_armBias_le {X Y : Type*} [Fintype X] [Fintype Y]
    (v : Y → ℝ) (law : X → Bool → Y → ℝ) (a : Bool) (e m : X → ℝ) (η : ℝ)
    (hη : 0 < η) (he : ∀ x, η ≤ e x) (hmass : ∀ x, 0 ≤ covariateMass law x) :
    |armBias v law a e m| ≤ η⁻¹ * ∑ x, covariateMass law x *
      (|m x - armRegression v law x a| * |e x - armPropensity law x a|) := by
  unfold armBias
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hex : 0 < e x := hη.trans_le (he x)
  have hde : 1 - armPropensity law x a / e x = (e x - armPropensity law x a) / e x := by
    field_simp
  rw [hde, abs_mul, abs_mul, abs_div, abs_of_nonneg (hmass x), abs_of_pos hex, div_eq_mul_inv]
  have hi : (e x)⁻¹ ≤ η⁻¹ := (inv_le_inv₀ hex hη).2 (he x)
  calc
    _ = (e x)⁻¹ * (covariateMass law x *
        (|m x - armRegression v law x a| * |e x - armPropensity law x a|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi
      (mul_nonneg (hmass x) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- The data-only augmentation scores both treatment arms on held-out rows. -/
noncomputable def learnedATE {R C : Type*} (covariate : R → C)
    (arm : R → Bool) (outcome : R → ℝ) (obs : ℕ → Ω → R)
    (n : ℕ) (ω : Ω) (k : ℕ) : ℝ := by
  classical
  let z := obs k ω
  let rows (j : Fin (n / 2)) := obs (trainingIndex n (firstHalf n k) j) ω
  let trainedMean (a : Bool) (c : C) : ℝ :=
    cellFit rows {z | covariate z = c ∧ arm z = a} outcome
  let trainedPropensity (a : Bool) (c : C) : ℝ :=
    clippedFraction rows {z | covariate z = c} (fun r => decide (arm r = a))
  exact drScore outcome (trainedPropensity true) (trainedMean true) true (covariate z) (arm z) z -
    drScore outcome (trainedPropensity false) (trainedMean false) false (covariate z) (arm z) z

/-- A finite treatment-effect law with heterogeneous effects across two strata. -/
def finitePotential (x a : Bool) : ℝ := if a then 2 + sign x else 0

/-- The structural covariate-averaged effect in the finite law equals two. -/
theorem finiteATE_population :
    (∫ z : Bool × Bool, finitePotential z.1 true - finitePotential z.1 false ∂fair.prod fair) = 2 := by
  let f (z : Bool × Bool) := finitePotential z.1 true - finitePotential z.1 false
  have hLp : MemLp f 2 (fair.prod fair) :=
    MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun z => by
        cases hz : z.1 <;> norm_num [f, finitePotential, hz, sign, Real.norm_eq_abs])
  rw [integral_prod f (hLp.integrable (by norm_num))]
  norm_num [f, finitePotential, fair, integral_bernoulliMeasure, sign]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 600000 in
/-- Learned cell outcomes are exact when both training halves see each treatment
cell. Fitted propensities are computed from the same training rows and clipped.
On the recovery event the residual term is zero for any fitted propensity. -/
theorem finiteATE_coverage (obs : ℕ → Ω → Bool × Bool)
    (hm : ∀ k, Measurable (obs k)) (hi : iIndepFun obs μ)
    (hl : ∀ k, HasLaw (obs k) (fair.prod fair) μ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | (2 : ℝ) ∈ scoreConfidenceSet
      (learnedATE Prod.fst Prod.snd (fun z => finitePotential z.1 z.2) obs) c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let cell (xa : Bool × Bool) : Set (Bool × Bool) := {xa.1} ×ˢ {xa.2}
  let bad (n : ℕ) := {ω | ∃ fold : Bool, ∃ xa, ∀ j,
      obs (trainingIndex n fold j) ω ∉ cell xa}
  have hCell (xa : Bool × Bool) : MeasurableSet (cell xa) :=
    (measurableSet_singleton _).prod (measurableSet_singleton _)
  have hPos (xa : Bool × Bool) : 0 < (fair.prod fair) (cell xa) := by
    unfold cell
    rw [Measure.prod_prod, fair_singleton, fair_singleton]
    norm_num
  have hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0) :=
    tendsto_absentInEitherFold obs hi hm hl cell hCell hPos
  let Y (k : ℕ) (ω : Ω) := finitePotential (obs k ω).1 true
  let fitted := learnedATE Prod.fst Prod.snd (fun z => finitePotential z.1 z.2) obs
  let oracle (z : Bool × Bool) := finitePotential z.1 true
  have ho : Measurable oracle := measurable_of_finite _
  have hY (k : ℕ) : Measurable (Y k) := ho.comp (hm k)
  have hFit (n k : ℕ) : Measurable (fun ω => fitted n ω k) := by
    let input (ω : Ω) : (Bool × Bool) × (Fin (n/2) → Bool × Bool) :=
      (obs k ω, fun j => obs (trainingIndex n (firstHalf n k) j) ω)
    have hInput : Measurable input :=
      (hm k).prodMk (Measurable.of_eval (fun j => hm (trainingIndex n (firstHalf n k) j)))
    let compute (p : (Bool × Bool) × (Fin (n/2) → Bool × Bool)) :=
      let m (a x : Bool) := cellFit p.2 {z | z.1 = x ∧ z.2 = a}
        (fun z => finitePotential z.1 z.2)
      let e (a x : Bool) := clippedFraction p.2 {z | z.1 = x} (fun r => decide (r.2 = a))
      drScore (fun z : Bool × Bool => finitePotential z.1 z.2) (e true) (m true)
        true p.1.1 p.1.2 p.1 -
      drScore (fun z : Bool × Bool => finitePotential z.1 z.2) (e false) (m false)
        false p.1.1 p.1.2 p.1
    change Measurable (compute ∘ input)
    exact (measurable_of_finite compute).comp hInput
  have hEq (n : ℕ) (ω : Ω) (hω : ω ∉ bad n) (k : ℕ) (_ : k < n) :
      fitted n ω k = Y k ω := by
    let z := obs k ω
    let rows (j : Fin (n/2)) := obs (trainingIndex n (firstHalf n k) j) ω
    let rm (a x : Bool) := cellFit rows {z | z.1 = x ∧ z.2 = a} (fun z => finitePotential z.1 z.2)
    let ep (a x : Bool) := clippedFraction rows {z | z.1 = x} (fun r => decide (r.2 = a))
    have hr (a : Bool) : rm a z.1 = finitePotential z.1 a := by
      unfold rm
      apply cellFit_eq_of_cell_constant
      · by_contra! h
        refine hω ⟨firstHalf n k, (z.1,a), fun j => ?_⟩
        change ¬ ((rows j).1 ∈ {z.1} ∧ (rows j).2 ∈ {a})
        intro hj
        exact h j (Set.mem_ofPred_eq.mpr ⟨Set.mem_singleton_iff.mp hj.1,
          Set.mem_singleton_iff.mp hj.2⟩)
      · intro r hr
        change r.1 = z.1 ∧ r.2 = a at hr
        rw [hr.1, hr.2]
    change drScore (fun z : Bool × Bool => finitePotential z.1 z.2) (ep true) (rm true)
      true z.1 z.2 z - drScore (fun z : Bool × Bool => finitePotential z.1 z.2)
      (ep false) (rm false) false z.1 z.2 z = finitePotential z.1 true
    unfold drScore
    rw [hr true, hr false]
    cases hz : z.2 <;> simp [hz, finitePotential]
  have hOracleLaw (k : ℕ) : HasLaw (Y k) ((fair.prod fair).map oracle) μ :=
    (⟨ho.aemeasurable, rfl⟩ : HasLaw oracle ((fair.prod fair).map oracle) (fair.prod fair)).comp (hl k)
  have hMean : (∫ ω, Y 0 ω ∂μ) = 2 := by
    have he := (hl 0).integral_comp (f := oracle) ho.aestronglyMeasurable
    change (∫ ω, Y 0 ω ∂μ) = _ at he
    rw [he, ← finiteATE_population]
    congr 1
    funext z
    simp [oracle,finitePotential]
  have hSq (ω : Ω) : (Y 0 ω - 2) ^ 2 = 1 := by
    change (2 + sign (obs 0 ω).1 - 2) ^ 2 = 1
    rw [add_sub_cancel_left, sign_sq]
  have hVar : Var[Y 0; μ] = (1 : ℝ)^2 := by
    rw [variance_eq_integral (hY 0).aemeasurable, hMean]
    simp [hSq]
  have hLp : MemLp (Y 0) 2 μ :=
    MemLp.of_bound (hY 0).aestronglyMeasurable 3 (Filter.Eventually.of_forall fun ω => by
      unfold Y finitePotential
      cases h : (obs 0 ω).1 <;> norm_num [h, sign, Real.norm_eq_abs])
  exact scoreConfidenceSet_coverage fitted Y hFit hY
    (hi.comp (fun _ => oracle) (fun _ => ho)) (fun k => (hOracleLaw k).identDistrib (hOracleLaw 0))
    hLp 2 hMean 1 zero_lt_one hVar bad hBad hEq c hc

end Econometrics.Estimation.CrossFitted
