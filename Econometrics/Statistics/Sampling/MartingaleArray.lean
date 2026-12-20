module

public import Mathlib.Probability.CentralLimitTheorem
public import Econometrics.Statistics.Sampling.ProbabilityLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! # Predictable quadratic variation for martingale-difference arrays -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped BigOperators ProbabilityTheory Topology ENNReal NNReal

namespace Econometrics.Statistics.MartingaleArray

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Increment k is observed at time k+1 and has conditional mean zero at time k.
Rows may use different filtrations. -/
structure Row (μ : Measure Ω) (length : ℕ) where
  filtration : Filtration ℕ mΩ
  increment : ℕ → Ω → ℝ
  adapted : ∀ k, StronglyMeasurable[filtration (k + 1)] (increment k)
  squareIntegrable : ∀ k, MemLp (increment k) 2 μ
  centered : ∀ k, μ[increment k | filtration k] =ᵐ[μ] 0

variable {length : ℕ}

/-- The increment's conditional second moment, measurable before the increment arrives. -/
noncomputable def Row.variance (R : Row μ length) (k : ℕ) : Ω → ℝ :=
  μ[(fun ω => R.increment k ω ^ 2) | R.filtration k]

noncomputable def Row.bracket (R : Row μ length) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, R.variance j ω

def Row.partialSum (R : Row μ length) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, R.increment j ω

noncomputable def Row.tail (R : Row μ length) (ε : ℝ) (k : ℕ) : Ω → ℝ :=
  μ[(fun ω => if ε < |R.increment k ω| then R.increment k ω ^ 2 else 0) | R.filtration k]

noncomputable def Row.lindeberg (R : Row μ length) (ε : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range length, R.tail ε j ω

/-- Conditional Lindeberg and predictable variance stabilization are both in probability. -/
structure Stabilizes (R : (n : ℕ) → Row μ n) (variance : ℝ≥0) : Prop where
  bracket : TendstoInMeasure μ (fun n => (R n).bracket n) atTop (fun _ => (variance : ℝ))
  lindeberg : ∀ ε > 0, TendstoInMeasure μ (fun n => (R n).lindeberg ε) atTop (fun _ => 0)

theorem Row.variance_nonneg (R : Row μ length) (k : ℕ) :
    0 ≤ᵐ[μ] R.variance k :=
  condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg (R.increment k ω))

theorem Row.variance_stronglyMeasurable (R : Row μ length) (k : ℕ) :
    StronglyMeasurable[R.filtration k] (R.variance k) := stronglyMeasurable_condExp

theorem Row.bracket_succ_stronglyMeasurable (R : Row μ length) (k : ℕ) :
    StronglyMeasurable[R.filtration k] (R.bracket (k + 1)) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  exact (R.variance_stronglyMeasurable j).mono
    (R.filtration.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem Row.partialSum_stronglyMeasurable (R : Row μ length) (k : ℕ) :
    StronglyMeasurable[R.filtration k] (R.partialSum k) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  exact (R.adapted j).mono
    (R.filtration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

/-- The truncation uses the next bracket value, which is already predictable. -/
noncomputable def Row.stopMask (R : Row μ length) (K : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if R.bracket (k + 1) ω ≤ K then 1 else 0

theorem Row.stopMask_stronglyMeasurable (R : Row μ length) (K : ℝ) (k : ℕ) :
    StronglyMeasurable[R.filtration k] (R.stopMask K k) := by
  exact (Measurable.ite ((R.bracket_succ_stronglyMeasurable k).measurable measurableSet_Iic)
    measurable_const measurable_const).stronglyMeasurable

theorem Row.stopMask_sq (R : Row μ length) (K : ℝ) (k : ℕ) (ω : Ω) :
    R.stopMask K k ω ^ 2 = R.stopMask K k ω := by
  unfold Row.stopMask
  split <;> norm_num

variable [IsProbabilityMeasure μ] in
noncomputable def Row.stop (R : Row μ length) (K : ℝ) : Row μ length where
  filtration := R.filtration
  increment := fun k ω => R.stopMask K k ω * R.increment k ω
  adapted k :=
    ((R.stopMask_stronglyMeasurable K k).mono (R.filtration.mono (Nat.le_succ k))).mul
      (R.adapted k)
  squareIntegrable k := by
    refine (R.squareIntegrable k).norm.mono'
      (((R.stopMask_stronglyMeasurable K k).mono (R.filtration.le k)).aestronglyMeasurable.mul
        (R.squareIntegrable k).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by
      change ‖R.stopMask K k ω * R.increment k ω‖ ≤ ‖R.increment k ω‖
      unfold Row.stopMask
      split <;> simp
  centered k := by
    change μ[R.stopMask K k * R.increment k | R.filtration k] =ᵐ[μ] 0
    have hLp : MemLp (R.stopMask K k * R.increment k) 2 μ := by
      refine (R.squareIntegrable k).norm.mono'
        (((R.stopMask_stronglyMeasurable K k).mono (R.filtration.le k)).aestronglyMeasurable.mul
          (R.squareIntegrable k).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun ω => by
        change ‖(if R.bracket (k + 1) ω ≤ K then (1 : ℝ) else 0) * R.increment k ω‖ ≤ ‖R.increment k ω‖
        split <;> simp
    refine (condExp_mul_of_stronglyMeasurable_left (R.stopMask_stronglyMeasurable K k)
      (hLp.integrable (by norm_num)) ((R.squareIntegrable k).integrable (by norm_num))).trans ?_
    filter_upwards [R.centered k] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
    rw [hω, mul_zero]

variable [IsProbabilityMeasure μ] in
theorem Row.stop_variance (R : Row μ length) (K : ℝ) (k : ℕ) :
    (R.stop K).variance k =ᵐ[μ] R.stopMask K k * R.variance k := by
  have hEq : (fun ω => (R.stop K).increment k ω ^ 2) =
      R.stopMask K k * (fun ω => R.increment k ω ^ 2) := by
    ext ω
    change (R.stopMask K k ω * R.increment k ω) ^ 2 =
      R.stopMask K k ω * R.increment k ω ^ 2
    rw [mul_pow, R.stopMask_sq]
  unfold Row.variance
  change μ[(fun ω => (R.stop K).increment k ω ^ 2) | R.filtration k] =ᵐ[μ] _
  rw [hEq]
  exact condExp_mul_of_stronglyMeasurable_left (R.stopMask_stronglyMeasurable K k)
    (hEq ▸ ((R.stop K).squareIntegrable k).integrable_sq) (R.squareIntegrable k).integrable_sq

/-- Taylor remainder for the unit complex phase through its quadratic term. -/
noncomputable def phaseError (u : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)

private theorem phaseError_small (u : ℝ) :
    ‖phaseError u‖ ≤ |u| ^ 3 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((u : ℂ) * Complex.I) 3
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at h
  convert h using 2
  simp only [phaseError]
  congr 1
  norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq]
  ring

private theorem phaseError_large (u : ℝ) (hu : 1 ≤ |u|) :
    ‖phaseError u‖ ≤ 4 * u ^ 2 := by
  have hnorm : ‖Complex.exp ((u : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hI : ‖(u : ℂ) * Complex.I‖ = |u| := by
    simp [Real.norm_eq_abs]
  have hs : ‖(u : ℂ) ^ 2 / 2‖ = |u| ^ 2 / 2 := by
    simp [norm_pow, Real.norm_eq_abs]
  have hs' : |u| ^ 2 = u ^ 2 := sq_abs _
  unfold phaseError
  calc
    _ ≤ ‖Complex.exp ((u : ℂ) * Complex.I)‖ +
        (‖1 + (u : ℂ) * Complex.I‖ + ‖(u : ℂ) ^ 2 / 2‖) :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 1 + ((1 + |u|) + |u| ^ 2 / 2) := by
      rw [hnorm, hs]
      gcongr
      simpa [hI] using norm_add_le (1 : ℂ) ((u : ℂ) * Complex.I)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg u)]

/-- A uniform quadratic bound away from zero and a cubic bound near zero yield
one inequality with the second-moment Lindeberg tail. -/
theorem norm_phaseError_le (δ u : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ‖phaseError u‖ ≤ (4 + Real.exp 1) *
      (δ * u ^ 2 + (if δ < |u| then u ^ 2 else 0)) := by
  have hE := (Real.exp_pos 1).le
  by_cases h : δ < |u|
  · rw [ite_eq_left h]
    have hh : ‖phaseError u‖ ≤ (4 + Real.exp 1) * u ^ 2 := by
      by_cases hu : 1 ≤ |u|
      · exact (phaseError_large u hu).trans (by gcongr; linarith)
      · apply (phaseError_small u).trans
        have hpow : |u| ^ 3 ≤ u ^ 2 := by
          rw [pow_succ, sq_abs]
          exact mul_le_of_le_one_right (sq_nonneg _) (le_of_not_ge hu)
        exact (mul_le_mul hpow (Real.exp_le_exp.mpr (le_of_not_ge hu))
          (Real.exp_pos _).le (sq_nonneg _)).trans (by linarith [mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (sq_nonneg u)])
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg hδ (sq_nonneg _))) (by positivity))
  · rw [ite_eq_right h, add_zero]
    apply (phaseError_small u).trans
    have hpow : |u| ^ 3 ≤ δ * u ^ 2 := by
      rw [pow_succ, sq_abs, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (sq_nonneg _)
    have hl := mul_le_mul hpow (Real.exp_le_exp.mpr ((le_of_not_gt h).trans hδ₁))
      (Real.exp_pos _).le (mul_nonneg hδ (sq_nonneg u))
    exact hl.trans (by nlinarith [mul_nonneg (sq_nonneg u) hδ])

section Stopping

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem bracket_monotone_at (R : Row μ length) (ω : Ω)
    (hω : ∀ j, 0 ≤ R.variance j ω) : Monotone (fun k => R.bracket k ω) := by
  intro j k hjk
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun i _ _ => hω i)

theorem Row.stop_partialSum_eq (R : Row μ length) (K : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂μ, R.bracket k ω ≤ K → (R.stop K).partialSum k ω = R.partialSum k ω := by
  filter_upwards [ae_all_iff.mpr R.variance_nonneg] with ω hω hk
  simp only [Pi.zero_apply] at hω
  have hmon := bracket_monotone_at R ω hω
  unfold Row.partialSum
  refine Finset.sum_congr rfl fun j hj => ?_
  change R.stopMask K j ω * R.increment j ω = R.increment j ω
  simp [Row.stopMask, (hmon (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hk]

theorem Row.stop_bracket_bounds (R : Row μ length) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᵐ ω ∂μ, ∀ k, 0 ≤ (R.stop K).bracket k ω ∧ (R.stop K).bracket k ω ≤ K ∧
      (R.bracket k ω ≤ K → (R.stop K).bracket k ω = R.bracket k ω) := by
  filter_upwards [ae_all_iff.mpr R.variance_nonneg,
    ae_all_iff.mpr (R.stop_variance K)] with ω hω hvar
  simp only [Pi.zero_apply] at hω
  have hmon := bracket_monotone_at R ω hω
  have hEq (k : ℕ) (hk : R.bracket k ω ≤ K) :
      (R.stop K).bracket k ω = R.bracket k ω := by
    unfold Row.bracket
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hvar j]
    simp [Row.stopMask, (hmon (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hk]
  intro k
  refine ⟨Finset.sum_nonneg (fun j _ => ?_), ?_, hEq k⟩
  · rw [hvar j]
    change 0 ≤ R.stopMask K j ω * R.variance j ω
    unfold Row.stopMask
    split <;> simp [hω j]
  · induction k with
    | zero => simpa [Row.bracket] using hK
    | succ k ih =>
      by_cases hk : R.bracket (k + 1) ω ≤ K
      · rw [hEq _ hk]
        exact hk
      · change (∑ j ∈ Finset.range (k + 1), (R.stop K).variance j ω) ≤ K
        rw [Finset.sum_range_succ, hvar k]
        change (∑ j ∈ Finset.range k, (R.stop K).variance j ω) ≤ K at ih
        simpa [Row.stopMask, hk] using ih

omit [IsProbabilityMeasure μ] in
private theorem rawTail_integrable (R : Row μ length) (ε : ℝ) (k : ℕ) :
    Integrable (fun ω => if ε < |R.increment k ω| then R.increment k ω ^ 2 else 0) μ := by
  have hm := ((R.adapted k).mono (R.filtration.le (k + 1))).measurable
  refine (R.squareIntegrable k).integrable_sq.mono' (Measurable.ite
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)) (hm.pow_const 2)
    measurable_const).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    split
    · simp [Real.norm_eq_abs]
    · simpa using sq_nonneg (R.increment k ω)

omit [IsProbabilityMeasure μ] in
theorem Row.tail_nonneg (R : Row μ length) (ε : ℝ) (k : ℕ) :
    0 ≤ᵐ[μ] R.tail ε k := by
  refine condExp_nonneg (Eventually.of_forall fun ω => ?_)
  change 0 ≤ (if ε < |R.increment k ω| then R.increment k ω ^ 2 else 0)
  split <;> positivity

omit [IsProbabilityMeasure μ] in
theorem Row.tail_le_variance (R : Row μ length) (ε : ℝ) (k : ℕ) :
    R.tail ε k ≤ᵐ[μ] R.variance k := by
  refine condExp_mono (rawTail_integrable R ε k) (R.squareIntegrable k).integrable_sq
    (Eventually.of_forall fun ω => ?_)
  change (if ε < |R.increment k ω| then R.increment k ω ^ 2 else 0) ≤ R.increment k ω ^ 2
  split
  · rfl
  · positivity

theorem Row.variance_le_tail (R : Row μ length) (ε : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂μ, R.variance k ω ≤ ε ^ 2 + R.tail ε k ω := by
  let T (ω : Ω) := if ε < |R.increment k ω| then R.increment k ω ^ 2 else 0
  let C (_ : Ω) := ε ^ 2
  have hT := rawTail_integrable R ε k
  have hC : Integrable C μ := integrable_const _
  have hl : R.variance k ≤ᵐ[μ] μ[C + T | R.filtration k] := by
    refine condExp_mono (R.squareIntegrable k).integrable_sq (hC.add hT)
      (Eventually.of_forall fun ω => ?_)
    change R.increment k ω ^ 2 ≤ ε ^ 2 + T ω
    by_cases hw : ε < |R.increment k ω|
    · simp [T, hw, le_add_of_nonneg_left (sq_nonneg ε)]
    · have hsq := pow_le_pow_left₀ (abs_nonneg (R.increment k ω)) (le_of_not_gt hw) 2
      simpa [T, hw, sq_abs] using hsq
  have hadd := condExp_add hC hT (R.filtration k)
  rw [show μ[C | R.filtration k] = C from condExp_const (R.filtration.le k) _] at hadd
  exact hl.trans_eq hadd

theorem Row.stop_tail_le (R : Row μ length) (ε K : ℝ) (hε : 0 ≤ ε) (k : ℕ) :
    (R.stop K).tail ε k ≤ᵐ[μ] R.tail ε k := by
  refine condExp_mono (rawTail_integrable (R.stop K) ε k) (rawTail_integrable R ε k)
    (Eventually.of_forall fun ω => ?_)
  change (if ε < |R.stopMask K k ω * R.increment k ω| then
    (R.stopMask K k ω * R.increment k ω) ^ 2 else 0) ≤
    (if ε < |R.increment k ω| then R.increment k ω ^ 2 else 0)
  by_cases hw : R.bracket (k + 1) ω ≤ K
  · simp [Row.stopMask, hw]
  · simp only [Row.stopMask, hw, ite_false, zero_mul, abs_zero, not_lt_of_ge hε, zero_pow (by decide : 2 ≠ 0)]
    split <;> positivity

/-- Large conditional variances are accounted for by the same truncated second moments. -/
theorem Row.sum_variance_sq_le (R : Row μ length) (ε : ℝ) :
    ∀ᵐ ω ∂μ, (∑ k ∈ Finset.range length, R.variance k ω ^ 2) ≤
      R.bracket length ω * (ε ^ 2 + R.lindeberg ε ω) := by
  filter_upwards [ae_all_iff.mpr R.variance_nonneg,
    ae_all_iff.mpr (R.tail_nonneg ε), ae_all_iff.mpr (R.variance_le_tail ε)] with ω hv ht hb
  unfold Row.bracket
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [pow_two]
  apply mul_le_mul_of_nonneg_left _ (hv k)
  exact (hb k).trans (add_le_add_right (Finset.single_le_sum (fun j _ => ht j) hk) _)

end Stopping

section Compensation

variable [IsProbabilityMeasure μ]

private theorem tendsto_integral_bounded_of_tendstoInMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (B : ℝ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ B)
    (h : TendstoInMeasure μ f atTop g) :
    Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, _, ha⟩ := (h.comp hns).exists_seq_tendsto_ae
  exact ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => hf (ns (ms n))) (integrable_const _) (fun n => hb (ns (ms n))) ha⟩

private noncomputable def phase (t x : ℝ) : ℂ :=
  Complex.exp ((↑(t * x) : ℂ) * Complex.I)

@[simp] private theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

private theorem phase_add (t x y : ℝ) : phase t (x + y) = phase t x * phase t y := by
  rw [phase, phase, phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private noncomputable def compensate (R : Row μ length) (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  phase t (R.partialSum k ω) * Complex.exp (Complex.ofReal (t ^ 2 / 2 * R.bracket k ω))

private noncomputable def predictableFactor (R : Row μ length) (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  phase t (R.partialSum k ω) * Complex.exp (Complex.ofReal (t ^ 2 / 2 * R.bracket (k + 1) ω))

omit [IsProbabilityMeasure μ] in
private theorem predictableFactor_stronglyMeasurable (R : Row μ length) (t : ℝ) (k : ℕ) :
    StronglyMeasurable[R.filtration k] (predictableFactor R t k) := by
  have hS := (R.partialSum_stronglyMeasurable k).measurable
  have hB := (R.bracket_succ_stronglyMeasurable k).measurable
  unfold predictableFactor phase
  exact (show Measurable[R.filtration k] _ from by fun_prop).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
private theorem compensate_stronglyMeasurable (R : Row μ length) (t : ℝ) (k : ℕ) :
    StronglyMeasurable (compensate R t k) := by
  have hS := ((R.partialSum_stronglyMeasurable k).mono (R.filtration.le k)).measurable
  have hB : Measurable (R.bracket k) :=
    Finset.measurable_fun_sum _ fun j _ =>
      ((R.variance_stronglyMeasurable j).mono (R.filtration.le j)).measurable
  unfold compensate phase
  exact (show Measurable _ from by fun_prop).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
private theorem norm_compensate (R : Row μ length) (t : ℝ) (k : ℕ) (ω : Ω) :
    ‖compensate R t k ω‖ = Real.exp (t ^ 2 / 2 * R.bracket k ω) := by
  rw [compensate, norm_mul, norm_phase, one_mul, Complex.norm_exp_ofReal]

omit [IsProbabilityMeasure μ] in
private theorem norm_predictableFactor (R : Row μ length) (t : ℝ) (k : ℕ) (ω : Ω) :
    ‖predictableFactor R t k ω‖ = Real.exp (t ^ 2 / 2 * R.bracket (k + 1) ω) := by
  rw [predictableFactor, norm_mul, norm_phase, one_mul, Complex.norm_exp_ofReal]

private theorem integral_smul_predictable_zero (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {D : Ω → ℝ} (hD : Integrable D μ) (hz : μ[D | m] =ᵐ[μ] 0) {G : Ω → ℂ}
    (hG : StronglyMeasurable[m] G) (hGD : Integrable (D • G) μ) :
    (∫ ω, (D • G) ω ∂μ) = 0 := by
  rw [← integral_condExp hm (f := D • G)]
  refine (integral_congr_ae ((condExp_smul_of_aestronglyMeasurable_right hD hGD
    hG.aestronglyMeasurable).trans ?_)).trans (integral_zero _ _)
  filter_upwards [hz] with ω hω
  simp only [Pi.zero_apply] at hω
  change μ[D | m] ω • G ω = 0
  rw [hω, zero_smul]

private theorem condExp_variance_residual (R : Row μ length) (k : ℕ) :
    μ[(fun ω => R.increment k ω ^ 2 - R.variance k ω) | R.filtration k] =ᵐ[μ] 0 := by
  let V := R.variance k
  have hV : Integrable V μ := integrable_condExp
  change μ[(fun ω => R.increment k ω ^ 2) - V | R.filtration k] =ᵐ[μ] 0
  refine (condExp_sub (R.squareIntegrable k).integrable_sq hV (R.filtration k)).trans ?_
  rw [condExp_of_stronglyMeasurable (R.filtration.le k) (R.variance_stronglyMeasurable k) hV]
  exact Eventually.of_forall fun ω => by change V ω - V ω = 0; exact sub_self _

private theorem phaseError_scaled_le (t ε x : ℝ) (hε : 0 ≤ ε) (htε : |t| * ε ≤ 1) :
    ‖phaseError (t * x)‖ ≤ (4 + Real.exp 1) * t ^ 2 *
      ((|t| * ε) * x ^ 2 + (if ε < |x| then x ^ 2 else 0)) := by
  have h := norm_phaseError_le (|t| * ε) (t * x) (mul_nonneg (abs_nonneg _) hε) htε
  rw [abs_mul, mul_pow] at h
  apply h.trans
  rw [mul_assoc (4 + Real.exp 1) (t ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases he : ε < |x|
  · simp only [he, ite_true]
    split
    · ring_nf
      exact le_rfl
    · nlinarith [sq_nonneg (t * x)]
  · have hf : ¬ |t| * ε < |t| * |x| :=
      not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt he) (abs_nonneg _))
    rw [ite_eq_right he, ite_eq_right hf]
    ring_nf
    exact le_rfl

private theorem norm_expNegError_le (c K v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v) (hvk : v ≤ K) :
    ‖Complex.exp ((↑(- (c * v))) : ℂ) - (1 - (↑(c * v) : ℂ))‖ ≤
      c ^ 2 * Real.exp (c * K) * v ^ 2 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (↑(- (c * v)) : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    pow_zero, pow_one, Nat.cast_one, div_one, zero_add, norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg hc hv)] at h
  rw [Complex.ofReal_neg, ← sub_eq_add_neg] at h
  rw [Complex.ofReal_neg]
  refine h.trans ?_
  calc
    _ ≤ (c * v) ^ 2 * Real.exp (c * K) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvk hc)) (by positivity)
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
private theorem integral_real_smul_integrable {D : Ω → ℝ} {G : Ω → ℂ}
    (hD : Integrable D μ) (hG : AEStronglyMeasurable G μ)
    (B : ℝ) (hb : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ B) : Integrable (D • G) μ := by
  refine (hD.norm.const_mul B).mono' (hD.aestronglyMeasurable.smul hG) ?_
  filter_upwards [hb] with ω hω
  change ‖D ω • G ω‖ ≤ B * ‖D ω‖
  rw [norm_smul, mul_comm B]
  exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)

omit [IsProbabilityMeasure μ] in
private theorem compensate_step (R : Row μ length) (t : ℝ) (k : ℕ) (ω : Ω) :
    compensate R t (k + 1) ω - compensate R t k ω =
      predictableFactor R t k ω *
        (phase t (R.increment k ω) -
          Complex.exp (Complex.ofReal (- (t ^ 2 / 2 * R.variance k ω)))) := by
  unfold compensate predictableFactor
  have hS : R.partialSum (k + 1) ω = R.partialSum k ω + R.increment k ω :=
    Finset.sum_range_succ _ _
  have hV : R.bracket (k + 1) ω = R.bracket k ω + R.variance k ω :=
    Finset.sum_range_succ _ _
  rw [hS, phase_add, hV, mul_sub]
  have hExp :
      Complex.exp (Complex.ofReal (t ^ 2 / 2 * (R.bracket k ω + R.variance k ω))) *
        Complex.exp (Complex.ofReal (- (t ^ 2 / 2 * R.variance k ω))) =
        Complex.exp (Complex.ofReal (t ^ 2 / 2 * R.bracket k ω)) := by
    rw [← Complex.exp_add, ← Complex.ofReal_add]
    congr 2
    ring
  rw [← hExp]
  ring

omit [IsProbabilityMeasure μ] in
private theorem Row.variance_le_bracket (R : Row μ length) {k : ℕ} (hk : k < length) :
    ∀ᵐ ω ∂μ, R.variance k ω ≤ R.bracket length ω := by
  filter_upwards [ae_all_iff.mpr R.variance_nonneg] with ω hω
  exact Finset.single_le_sum (fun j _ => hω j) (Finset.mem_range.mpr hk)

private theorem compensate_step_bound (R : Row μ length) (t K ε : ℝ)
    (hε : 0 ≤ ε) (htε : |t| * ε ≤ 1)
    (hB : ∀ᵐ ω ∂μ, R.bracket length ω ≤ K) (k : ℕ) (hk : k < length) :
    ‖(∫ ω, compensate R t (k + 1) ω ∂μ) - ∫ ω, compensate R t k ω ∂μ‖ ≤
      Real.exp (t ^ 2 / 2 * K) *
      ((4 + Real.exp 1) * t ^ 2 *
        ((|t| * ε) * (∫ ω, R.variance k ω ∂μ) + ∫ ω, R.tail ε k ω ∂μ) +
        (t ^ 2 / 2) ^ 2 * Real.exp (t ^ 2 / 2 * K) * ∫ ω, R.variance k ω ^ 2 ∂μ) := by
  let c := t ^ 2 / 2
  let B := Real.exp (c * K)
  let L := (4 + Real.exp 1) * t ^ 2
  let P := predictableFactor R t k
  let D := R.increment k
  let V := R.variance k
  let W (ω : Ω) := D ω ^ 2 - V ω
  let G1 (ω : Ω) := ((t : ℂ) * Complex.I) * P ω
  let G2 (ω : Ω) := (-(c : ℂ)) * P ω
  let T (ω : Ω) := if ε < |D ω| then D ω ^ 2 else 0
  let E (ω : Ω) := P ω * (phaseError (t * D ω) -
    (Complex.exp (↑(- (c * V ω)) : ℂ) - (1 - (↑(c * V ω) : ℂ))))
  have hD : Integrable D μ := (R.squareIntegrable k).integrable (by norm_num)
  have hW : Integrable W μ := (R.squareIntegrable k).integrable_sq.sub integrable_condExp
  have hba (j : ℕ) (hj : j ≤ length) : ∀ᵐ ω ∂μ, R.bracket j ω ≤ K := by
    filter_upwards [ae_all_iff.mpr R.variance_nonneg, hB] with ω hv hω
    exact (bracket_monotone_at R ω hv hj).trans hω
  have hPB : ∀ᵐ ω ∂μ, ‖P ω‖ ≤ B := by
    filter_upwards [hba (k + 1) (Nat.succ_le_of_lt hk)] with ω hω
    rw [norm_predictableFactor]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by positivity))
  have hVBound : ∀ᵐ ω ∂μ, V ω ≤ K := by
    filter_upwards [R.variance_le_bracket hk, hB] with ω hv hω
    exact hv.trans hω
  have hVInt : Integrable (fun ω => V ω ^ 2) μ := by
    have hm : AEStronglyMeasurable (R.variance k) μ :=
      ((R.variance_stronglyMeasurable k).mono (R.filtration.le k)).aestronglyMeasurable
    refine (integrable_const (K ^ 2)).mono' (hm.pow 2) ?_
    filter_upwards [R.variance_nonneg k, hVBound] with ω hv hω
    change 0 ≤ V ω at hv
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hv hω 2
  have hCI (j : ℕ) (hj : j ≤ length) : Integrable (compensate R t j) μ := by
    refine (integrable_const B).mono' (compensate_stronglyMeasurable R t j).aestronglyMeasurable ?_
    filter_upwards [hba j hj] with ω hω
    rw [norm_compensate]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by positivity))
  have hP := predictableFactor_stronglyMeasurable R t k
  have hg1 : StronglyMeasurable[R.filtration k] G1 := stronglyMeasurable_const.mul hP
  have hg2 : StronglyMeasurable[R.filtration k] G2 := stronglyMeasurable_const.mul hP
  have hi1 : Integrable (D • G1) μ := by
    refine integral_real_smul_integrable hD ((hg1.mono (R.filtration.le k)).aestronglyMeasurable)
      (‖(t : ℂ) * Complex.I‖ * B) ?_
    filter_upwards [hPB] with ω hω
    rw [show G1 ω = ((t : ℂ) * Complex.I) * P ω from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have hi2 : Integrable (W • G2) μ := by
    refine integral_real_smul_integrable hW ((hg2.mono (R.filtration.le k)).aestronglyMeasurable)
      (‖-(c : ℂ)‖ * B) ?_
    filter_upwards [hPB] with ω hω
    rw [show G2 ω = (-(c : ℂ)) * P ω from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have hZ1 := integral_smul_predictable_zero (R.filtration k) (R.filtration.le k)
    hD (R.centered k) hg1 hi1
  have hZ2 := integral_smul_predictable_zero (R.filtration k) (R.filtration.le k)
    hW (condExp_variance_residual R k) hg2 hi2
  have hEq : compensate R t (k + 1) - compensate R t k = D • G1 + W • G2 + E := by
    ext ω
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', compensate_step]
    dsimp [W, G1, G2, E, phaseError, phase]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    have hc : (c : ℂ) = (t : ℂ)^2 / 2 := by unfold c; push_cast; rfl
    rw [hc]
    simp only [D, V, P, c, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hE : Integrable E μ := by
    rw [show E = (compensate R t (k + 1) - compensate R t k) - (D • G1 + W • G2) by rw [hEq, add_sub_cancel_left]]
    exact ((hCI (k + 1) (Nat.succ_le_of_lt hk)).sub (hCI k (Nat.le_of_lt hk))).sub (hi1.add hi2)
  rw [← integral_sub' (hCI (k + 1) (Nat.succ_le_of_lt hk)) (hCI k (Nat.le_of_lt hk)),
    hEq, integral_add' (hi1.add hi2) hE, integral_add' hi1 hi2, hZ1, hZ2, zero_add, zero_add]
  apply (norm_integral_le_integral_norm E).trans
  let U (ω : Ω) := B * (L * ((|t| * ε) * D ω ^ 2 + T ω) + (c ^ 2 * B) * V ω ^ 2)
  have hT : Integrable T μ := rawTail_integrable R ε k
  have hD2 : Integrable (fun ω => (|t| * ε) * D ω ^ 2) μ :=
    (R.squareIntegrable k).integrable_sq.const_mul _
  have hA : Integrable (fun ω => L * ((|t| * ε) * D ω ^ 2 + T ω)) μ := (hD2.add hT).const_mul _
  have hQ : Integrable (fun ω => (c ^ 2 * B) * V ω ^ 2) μ := hVInt.const_mul _
  have hUI : Integrable U μ := (hA.add hQ).const_mul _
  have hU : (fun ω => ‖E ω‖) ≤ᵐ[μ] U := by
    filter_upwards [hPB, hVBound, R.variance_nonneg k] with ω hp hv hv0
    have h1 := phaseError_scaled_le t ε (D ω) hε htε
    have h2 := norm_expNegError_le c K (V ω) (by unfold c; positivity) hv0 hv
    unfold E U
    rw [norm_mul]
    exact mul_le_mul hp ((norm_sub_le _ _).trans (add_le_add h1 h2))
      (norm_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∫ ω, U ω ∂μ := integral_mono_ae hE.norm hUI hU
    _ = _ := by
      unfold U
      rw [integral_const_mul, integral_add hA hQ, integral_const_mul, integral_add hD2 hT,
        integral_const_mul, integral_const_mul]
      have hd : (∫ ω, V ω ∂μ) = ∫ ω, D ω ^ 2 ∂μ :=
        integral_condExp (R.filtration.le k)
      have ht : (∫ ω, R.tail ε k ω ∂μ) = ∫ ω, T ω ∂μ :=
        integral_condExp (R.filtration.le k)
      rw [← hd, ← ht]

omit [IsProbabilityMeasure μ] in
private theorem Row.lindeberg_integrable (R : Row μ length) (ε : ℝ) :
    Integrable (R.lindeberg ε) μ := integrable_finsetSum _ fun _ _ => integrable_condExp

omit [IsProbabilityMeasure μ] in
private theorem Row.lindeberg_bounds (R : Row μ length) (ε : ℝ) :
    ∀ᵐ ω ∂μ, 0 ≤ R.lindeberg ε ω ∧ R.lindeberg ε ω ≤ R.bracket length ω := by
  filter_upwards [ae_all_iff.mpr (R.tail_nonneg ε), ae_all_iff.mpr (R.tail_le_variance ε)] with ω hz hl
  exact ⟨Finset.sum_nonneg (fun j _ => hz j), Finset.sum_le_sum fun j _ => hl j⟩

private theorem compensate_terminal_bound (R : Row μ length) (t K ε : ℝ)
    (hε : 0 ≤ ε) (htε : |t| * ε ≤ 1)
    (hB : ∀ᵐ ω ∂μ, R.bracket length ω ≤ K) :
    ‖(∫ ω, compensate R t length ω ∂μ) - 1‖ ≤
      Real.exp (t ^ 2 / 2 * K) *
      ((4 + Real.exp 1) * t ^ 2 * ((|t| * ε) * K + ∫ ω, R.lindeberg ε ω ∂μ) +
        (t ^ 2 / 2) ^ 2 * Real.exp (t ^ 2 / 2 * K) *
          (K * (ε ^ 2 + ∫ ω, R.lindeberg ε ω ∂μ))) := by
  let c := t ^ 2 / 2
  let B := Real.exp (c * K)
  let L := (4 + Real.exp 1) * t ^ 2
  let C (k : ℕ) := ∫ ω, compensate R t k ω ∂μ
  have hC : C 0 = 1 := by simp [C, compensate, phase, Row.bracket, Row.partialSum]
  have hsteps (j : ℕ) : ‖C j - 1‖ ≤ ∑ k ∈ Finset.range j, ‖C (k + 1) - C k‖ := by
    induction j with
    | zero => simp [hC]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      calc
        _ = ‖(C j - 1) + (C (j + 1) - C j)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left ih _)
  have hVInt (k : ℕ) (hk : k ∈ Finset.range length) :
      Integrable (fun ω => R.variance k ω ^ 2) μ := by
    have hm : AEStronglyMeasurable (R.variance k) μ :=
      ((R.variance_stronglyMeasurable k).mono (R.filtration.le k)).aestronglyMeasurable
    refine (integrable_const (K ^ 2)).mono' (hm.pow 2) ?_
    filter_upwards [R.variance_nonneg k, R.variance_le_bracket (Finset.mem_range.mp hk), hB]
      with ω hv hvK hb
    change 0 ≤ R.variance k ω at hv
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hv (hvK.trans hb) 2
  have hVs : (∑ k ∈ Finset.range length, ∫ ω, R.variance k ω ^ 2 ∂μ) ≤
      K * (ε ^ 2 + ∫ ω, R.lindeberg ε ω ∂μ) := by
    rw [← integral_finsetSum _ hVInt]
    have hI := R.lindeberg_integrable ε
    have hK' : (∫ ω, K * (ε ^ 2 + R.lindeberg ε ω) ∂μ) =
        K * (ε ^ 2 + ∫ ω, R.lindeberg ε ω ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hI]
      simp
    rw [← hK']
    refine integral_mono_ae (integrable_finsetSum _ hVInt)
      (((integrable_const _).add hI).const_mul K) ?_
    filter_upwards [R.sum_variance_sq_le ε, R.lindeberg_bounds ε, hB] with ω hs hl hb
    exact hs.trans (mul_le_mul_of_nonneg_right hb (add_nonneg (sq_nonneg _) hl.1))
  have hv : (∑ k ∈ Finset.range length, ∫ ω, R.variance k ω ∂μ) ≤ K := by
    rw [← integral_finsetSum _ (fun k _ => show Integrable (R.variance k) μ from integrable_condExp)]
    have hI : Integrable (R.bracket length) μ :=
      integrable_finsetSum _ fun _ _ => integrable_condExp
    have hh := integral_mono_ae hI (integrable_const K) hB
    change (∫ ω, R.bracket length ω ∂μ) ≤ K
    simpa only [integral_const, probReal_univ, one_smul] using hh
  have ht : (∑ k ∈ Finset.range length, ∫ ω, R.tail ε k ω ∂μ) =
      ∫ ω, R.lindeberg ε ω ∂μ := by
    unfold Row.lindeberg
    rw [integral_finsetSum _ (fun k _ => show Integrable (R.tail ε k) μ from integrable_condExp)]
  apply (hsteps length).trans
  calc
    _ ≤ ∑ k ∈ Finset.range length, B *
        (L * ((|t| * ε) * (∫ ω, R.variance k ω ∂μ) + ∫ ω, R.tail ε k ω ∂μ) +
          c ^ 2 * B * ∫ ω, R.variance k ω ^ 2 ∂μ) :=
      Finset.sum_le_sum fun k hk => compensate_step_bound R t K ε hε htε hB k (Finset.mem_range.mp hk)
    _ = B * (L * ((|t| * ε) * (∑ k ∈ Finset.range length, ∫ ω, R.variance k ω ∂μ) +
          ∫ ω, R.lindeberg ε ω ∂μ) +
        c ^ 2 * B * (∑ k ∈ Finset.range length, ∫ ω, R.variance k ω ^ 2 ∂μ)) := by
      rw [← ht]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by
      gcongr

private theorem compensate_tendsto_one (R : (n : ℕ) → Row μ n) (t K : ℝ)
    (hB : ∀ n, ∀ᵐ ω ∂μ, (R n).bracket n ω ≤ K)
    (hL : ∀ ε > 0, TendstoInMeasure μ (fun n => (R n).lindeberg ε) atTop (fun _ => 0)) :
    Tendsto (fun n => ∫ ω, compensate (R n) t n ω ∂μ) atTop (𝓝 1) := by
  let c := t ^ 2 / 2
  let B := Real.exp (c * K)
  let L := (4 + Real.exp 1) * t ^ 2
  let Q (p : ℝ × ℝ) := B * (L * ((|t| * p.1) * K + p.2) + c ^ 2 * B * (K * (p.1 ^ 2 + p.2)))
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hQ0 : Q (0, 0) = 0 := by simp [Q]
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hQevent : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), Q p < η :=
    (hQ.continuousAt (x := (0, 0))).eventually_lt_const (show Q (0, 0) < η by rw [hQ0]; exact hη)
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hQevent
  let ε := min (δ / 2) (1 / (|t| + 1))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have htε : |t| * ε ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (1 / (|t| + 1))) (abs_nonneg t)
    apply hh.trans
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith
  have hED : Tendsto (fun n => ∫ ω, (R n).lindeberg ε ω ∂μ) atTop (𝓝 0) := by
    have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖(R n).lindeberg ε ω‖ ≤ K := by
      filter_upwards [(R n).lindeberg_bounds ε, hB n] with ω hl hn
      rw [Real.norm_eq_abs, abs_of_nonneg hl.1]
      exact hl.2.trans hn
    simpa using tendsto_integral_bounded_of_tendstoInMeasure
      (fun n => ((R n).lindeberg_integrable ε).aestronglyMeasurable) K hb (hL ε he)
  filter_upwards [Metric.tendsto_nhds.1 hED δ hδ] with n hn
  rw [dist_eq_norm]
  apply (compensate_terminal_bound (R n) t K ε he.le htε (hB n)).trans_lt
  change Q (ε, ∫ ω, (R n).lindeberg ε ω ∂μ) < η
  refine hBall (a := (ε, ∫ ω, (R n).lindeberg ε ω ∂μ)) ?_
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by rw [Real.dist_eq, sub_zero, abs_of_nonneg he.le]; exact (min_le_left _ _).trans_lt (by linarith), hn⟩

private theorem terminal_charFun_tendsto_bounded (R : (n : ℕ) → Row μ n) (t K : ℝ)
    {v : ℝ≥0}
    (hB : ∀ n, ∀ᵐ ω ∂μ, (R n).bracket n ω ≤ K) (hStab : Stabilizes R v) :
    Tendsto (fun n => ∫ ω, phase t ((R n).partialSum n ω) ∂μ)
      atTop (𝓝 (Complex.exp (Complex.ofReal (- (t ^ 2 / 2 * (v : ℝ)))))) := by
  let c := t ^ 2 / 2
  let B := Real.exp (c * K)
  let a := Complex.exp (↑(- (c * v)) : ℂ)
  let F (x : ℝ) := Complex.exp (↑(- (c * x)) : ℂ)
  let G (x : ℝ) := ‖F x - a‖
  have hc : 0 ≤ c := by unfold c; positivity
  have hGc : Continuous G := by unfold G F; fun_prop
  have hG0 : G v = 0 := by simp [G, F, a]
  have hBM (n : ℕ) : StronglyMeasurable ((R n).bracket n) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      ((R n).variance_stronglyMeasurable j).mono ((R n).filtration.le j)
  have hBN (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ (R n).bracket n ω := by
    filter_upwards [ae_all_iff.mpr (R n).variance_nonneg] with ω hw
    exact Finset.sum_nonneg fun j _ => hw j
  have hG (n : ℕ) : ∀ᵐ ω ∂μ, ‖G ((R n).bracket n ω)‖ ≤ 2 := by
    filter_upwards [hBN n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    apply (norm_sub_le _ _).trans
    have hF (x : ℝ) (hx : 0 ≤ x) : ‖F x‖ ≤ 1 := by
      unfold F
      rw [Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hx))
    exact (add_le_add (hF _ hω) (hF _ v.coe_nonneg)).trans (by norm_num)
  have hGI : Tendsto (fun n => ∫ ω, G ((R n).bracket n ω) ∂μ) atTop (𝓝 0) := by
    have hh := Econometrics.Statistics.tendstoInMeasure_continuousAt_const hStab.bracket hGc.continuousAt
    rw [hG0] at hh
    simpa using tendsto_integral_bounded_of_tendstoInMeasure
      (fun n => (hGc.measurable.comp (hBM n).measurable).aestronglyMeasurable) 2 hG hh
  let U (n : ℕ) := ∫ ω, phase t ((R n).partialSum n ω) ∂μ
  let W (n : ℕ) := ∫ ω, compensate (R n) t n ω ∂μ
  have hdiff : ∀ n, ‖U n - a * W n‖ ≤ B * ∫ ω, G ((R n).bracket n ω) ∂μ := by
    intro n
    have hp : Integrable (fun ω => phase t ((R n).partialSum n ω)) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => (norm_phase _ _).le)
      have hh := (((R n).partialSum_stronglyMeasurable n).mono ((R n).filtration.le n)).measurable
      unfold phase
      fun_prop
    have hcI : Integrable (compensate (R n) t n) μ := by
      refine (integrable_const B).mono' (compensate_stronglyMeasurable (R n) t n).aestronglyMeasurable ?_
      filter_upwards [hB n] with ω hω
      rw [norm_compensate]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hc)
    have hEq (ω : Ω) :
        phase t ((R n).partialSum n ω) - a * compensate (R n) t n ω =
          compensate (R n) t n ω * (F ((R n).bracket n ω) - a) := by
      unfold compensate F
      rw [mul_sub, mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero,
        Complex.exp_zero, mul_one]
      ring
    have hE := hp.sub (hcI.const_mul a)
    have hD : Integrable (fun ω => B * G ((R n).bracket n ω)) μ := by
      apply Integrable.const_mul _ B
      exact (integrable_const (2 : ℝ)).mono'
        (hGc.measurable.comp (hBM n).measurable).aestronglyMeasurable (hG n)
    unfold U W
    rw [← integral_const_mul, ← integral_sub hp (hcI.const_mul a)]
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    refine integral_mono_ae hE.norm hD ?_
    filter_upwards [hB n] with ω hω
    change ‖phase t ((R n).partialSum n ω) - a * compensate (R n) t n ω‖ ≤ _
    rw [hEq, norm_mul, norm_compensate]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hc)) (norm_nonneg _)
  have h0 : Tendsto (fun n => U n - a * W n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hh := hGI.const_mul B
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => norm_nonneg _) hdiff
  have hW : Tendsto W atTop (𝓝 1) := compensate_tendsto_one R t K hB hStab.lindeberg
  have h1 := hW.const_mul a
  rw [mul_one] at h1
  have h := h0.add h1
  simpa only [sub_add_cancel, zero_add] using h

private theorem terminal_tendstoInDistribution_bounded {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (R : (n : ℕ) → Row μ n) {K : ℝ} {v : ℝ≥0}
    (hB : ∀ n, ∀ᵐ ω ∂μ, (R n).bracket n ω ≤ K) (hStab : Stabilizes R v)
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    TendstoInDistribution (fun n => (R n).partialSum n) atTop Z (fun _ => μ) μ' := by
  have hS (n : ℕ) : AEMeasurable ((R n).partialSum n) μ :=
    (((R n).partialSum_stronglyMeasurable n).mono ((R n).filtration.le n)).aemeasurable
  refine ⟨hS, hZ.aemeasurable, ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_⟩
  change Tendsto (fun n => charFun (μ.map ((R n).partialSum n)) t) atTop (𝓝 (charFun (μ'.map Z) t))
  rw [hZ.map_eq, charFun_gaussianReal]
  have hInt (n : ℕ) :
      charFun (μ.map ((R n).partialSum n)) t = ∫ ω, phase t ((R n).partialSum n ω) ∂μ := by
    rw [charFun_apply_real, integral_map (hS n) (by fun_prop)]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by simp only [phase, Complex.ofReal_mul]
  simp only [hInt]
  convert terminal_charFun_tendsto_bounded R t K hB hStab using 4
  push_cast
  ring

end Compensation

section TerminalLimit

variable [IsProbabilityMeasure μ]

/-- A scalar martingale-difference array satisfying the predictable variance and conditional
Lindeberg conditions converges to a centered Gaussian with the stated variance. In
particular, the same result applies to the degenerate zero-variance direction. -/
theorem terminal_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (R : (n : ℕ) → Row μ n) {v : ℝ≥0} (hStab : Stabilizes R v)
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    TendstoInDistribution (fun n => (R n).partialSum n) atTop Z (fun _ => μ) μ' := by
  let K := (v : ℝ) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let S (n : ℕ) := (R n).stop K
  have hBad : Tendsto (fun n => μ {ω | K < (R n).bracket n ω}) atTop (𝓝 0) := by
    have ht := tendstoInMeasure_iff_dist.mp hStab.bracket 1 (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hω
    change K < (R n).bracket n ω at hω
    change 1 ≤ dist ((R n).bracket n ω) (v : ℝ)
    rw [Real.dist_eq]
    exact (show 1 ≤ (R n).bracket n ω - v by dsimp [K] at hω; linarith).trans (le_abs_self _)
  have hB (n : ℕ) := (R n).stop_bracket_bounds K hK
  have hSB (n : ℕ) : ∀ᵐ ω ∂μ, (S n).bracket n ω ≤ K := (hB n).mono fun _ h => (h n).2.1
  have hBracket : TendstoInMeasure μ (fun n => (S n).bracket n) atTop (fun _ => (v : ℝ)) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    have ht := (tendstoInMeasure_iff_dist.mp hStab.bracket ε hε).add hBad
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro n
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hB n] with ω hω hw
    by_cases hb : K < (R n).bracket n ω
    · exact Or.inr hb
    · left
      change ε ≤ dist ((R n).bracket n ω) (v : ℝ)
      change ε ≤ dist ((S n).bracket n ω) (v : ℝ) at hw
      rwa [(hω n).2.2 (le_of_not_gt hb)] at hw
  have hLindeberg (ε : ℝ) (hε : 0 < ε) :
      TendstoInMeasure μ (fun n => (S n).lindeberg ε) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_dist.mpr fun δ hδ => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp (hStab.lindeberg ε hε) δ hδ) (fun _ => bot_le) ?_
    intro n
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr ((R n).stop_tail_le ε K hε.le),
      (S n).lindeberg_bounds ε, (R n).lindeberg_bounds ε] with ω ht hs hr hw
    change δ ≤ dist ((S n).lindeberg ε ω) 0 at hw
    change δ ≤ dist ((R n).lindeberg ε ω) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hw
    exact hw.trans (Finset.sum_le_sum fun j _ => ht j)
  have hStop := terminal_tendstoInDistribution_bounded S hSB ⟨hBracket, hLindeberg⟩ Z hZ
  have hDiff : TendstoInMeasure μ
      (fun n ω => (R n).partialSum n ω - (S n).partialSum n ω) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBad (fun _ => bot_le) ?_
    intro n
    apply measure_mono_ae
    filter_upwards [(R n).stop_partialSum_eq K n] with ω hh hw
    by_contra! hn
    change ε ≤ dist ((R n).partialSum n ω - (S n).partialSum n ω) 0 at hw
    rw [hh hn, sub_self, dist_self] at hw
    exact (not_le_of_gt hε) hw
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ Z hStop hDiff fun n =>
    (((R n).partialSum_stronglyMeasurable n).mono ((R n).filtration.le n)).aemeasurable

end TerminalLimit

section Projection

variable [IsProbabilityMeasure μ] {J : Type*} [Fintype J]

/-- Finite-dimensional increments share a row filtration, with one martingale-difference
condition per coordinate. -/
structure VectorRow (μ : Measure Ω) (length : ℕ) (J : Type*) where
  filtration : Filtration ℕ mΩ
  increment : ℕ → J → Ω → ℝ
  adapted : ∀ k i, StronglyMeasurable[filtration (k + 1)] (increment k i)
  squareIntegrable : ∀ k i, MemLp (increment k i) 2 μ
  centered : ∀ k i, μ[increment k i | filtration k] =ᵐ[μ] 0

noncomputable def VectorRow.project (R : VectorRow μ length J) (a : J → ℝ) : Row μ length where
  filtration := R.filtration
  increment k ω := ∑ i, a i * R.increment k i ω
  adapted k := Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    stronglyMeasurable_const.mul (R.adapted k i)
  squareIntegrable k := memLp_finsetSum _ fun i _ => (R.squareIntegrable k i).const_mul _
  centered k := by
    let X (i : J) := a i • R.increment k i
    have hI (i : J) : Integrable (X i) μ := ((R.squareIntegrable k i).integrable (by norm_num)).smul _
    change μ[(fun ω => ∑ i, X i ω) | R.filtration k] =ᵐ[μ] 0
    simp only [← Finset.sum_apply]
    refine (condExp_finsetSum (s := Finset.univ) (fun i _ => hI i) (R.filtration k)).trans ?_
    have hZ (i : J) : μ[X i | R.filtration k] =ᵐ[μ] 0 := by
      refine (condExp_smul (a i) (R.increment k i) (R.filtration k)).trans ?_
      filter_upwards [R.centered k i] with ω hω
      simp [hω]
    filter_upwards [Filter.eventually_all.mpr hZ] with ω hw
    simp only [Finset.sum_apply, hw, Pi.zero_apply, Finset.sum_const_zero]

/-- The predictable covariance matrix for an increment. Its entries are conditional second
cross moments because each coordinate is a martingale difference. -/
noncomputable def VectorRow.covariance (R : VectorRow μ length J) (k : ℕ) (i j : J) : Ω → ℝ :=
  μ[R.increment k i * R.increment k j | R.filtration k]

/-- Exact conditional variance of an arbitrary fixed linear projection. -/
theorem VectorRow.project_variance (R : VectorRow μ length J) (a : J → ℝ) (k : ℕ) :
    (R.project a).variance k =ᵐ[μ] fun ω =>
      ∑ i, ∑ j, (a i * a j) * R.covariance k i j ω := by
  let W (i j : J) := (a i * a j) • (R.increment k i * R.increment k j)
  have hW (i j : J) : Integrable (W i j) μ :=
    ((R.squareIntegrable k i).integrable_mul (R.squareIntegrable k j)).smul _
  have hEq : (fun ω => (R.project a).increment k ω ^ 2) = ∑ i, ∑ j, W i j := by
    ext ω
    simp only [VectorRow.project, pow_two, Finset.sum_mul_sum, Finset.sum_apply, W,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold Row.variance
  rw [hEq]
  change μ[(∑ i, ∑ j, W i j) | R.filtration k] =ᵐ[μ] _
  have hi (i : J) : μ[(∑ j, W i j) | R.filtration k] =ᵐ[μ]
      fun ω => ∑ j, (a i * a j) * R.covariance k i j ω := by
    refine (condExp_finsetSum (s := Finset.univ) (fun j _ => hW i j) (R.filtration k)).trans ?_
    filter_upwards [Filter.eventually_all.mpr (fun j => condExp_smul (a i * a j)
      (R.increment k i * R.increment k j) (R.filtration k))] with ω hw
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hw j
  refine (condExp_finsetSum (s := Finset.univ)
    (fun i _ => integrable_finsetSum' _ fun j _ => hW i j) (R.filtration k)).trans ?_
  filter_upwards [Filter.eventually_all.mpr hi] with ω hw
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hw i

/-- A fixed vector projection has a Gaussian terminal law with variance given by the
limiting conditional covariance quadratic form. The same conclusion gives a point mass
for a zero quadratic form. -/
theorem VectorRow.terminal_projection {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (R : (n : ℕ) → VectorRow μ n J) (a : J → ℝ) (Sigma : J → J → ℝ) {v : ℝ≥0}
    (hSigma : ∑ i, ∑ j, (a i * a j) * Sigma i j = (v : ℝ))
    (hQ : TendstoInMeasure μ (fun n ω => ∑ k ∈ Finset.range n,
      ∑ i, ∑ j, (a i * a j) * (R n).covariance k i j ω) atTop
        (fun _ => ∑ i, ∑ j, (a i * a j) * Sigma i j))
    (hL : ∀ ε > 0, TendstoInMeasure μ (fun n => ((R n).project a).lindeberg ε) atTop (fun _ => 0))
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    TendstoInDistribution (fun n => ((R n).project a).partialSum n) atTop Z (fun _ => μ) μ' := by
  rw [hSigma] at hQ
  refine terminal_tendstoInDistribution (fun n => (R n).project a) ⟨?_, hL⟩ Z hZ
  refine hQ.congr (fun n => ?_) EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => (R n).project_variance a k)] with ω hω
  unfold Row.bracket
  exact Finset.sum_congr rfl fun k _ => (hω k).symm

end Projection

end Econometrics.Statistics.MartingaleArray
















