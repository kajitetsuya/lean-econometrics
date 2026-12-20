module

public import Econometrics.Statistics.Sampling.MartingaleArray
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic

/-! # Adaptive two-arm inverse-propensity scores -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology BigOperators NNReal

namespace Econometrics.Statistics.AdaptiveTwoArm

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Binary assignment is observed at the next time. Its assignment probability is predictable,
and the conditional randomization law specifies the mean of the binary indicator. -/
structure Design (μ : Measure Ω) where
  filtration : Filtration ℕ m
  arm : ℕ → Ω → ℝ
  propensity : ℕ → Ω → ℝ
  adapted : ∀ k, StronglyMeasurable[filtration (k + 1)] (arm k)
  predictable : ∀ k, StronglyMeasurable[filtration k] (propensity k)
  binary : ∀ k ω, arm k ω = 0 ∨ arm k ω = 1
  overlap : ∀ k ω, propensity k ω ∈ Set.Ioo (0 : ℝ) 1
  law : ∀ k, μ[arm k | filtration k] =ᵐ[μ] propensity k

namespace Design

variable (D : Design μ)

/-- For fixed potential outcomes the observed outcome is selected by the realized arm. -/
def observedOutcome (a b : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  D.arm k ω * a + (1 - D.arm k ω) * b

/-- Observable inverse-propensity score for the treatment-minus-control contrast. -/
noncomputable def score (a b : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  D.observedOutcome a b k ω *
    (D.arm k ω / D.propensity k ω - (1 - D.arm k ω) / (1 - D.propensity k ω))

omit [IsProbabilityMeasure μ] in
theorem score_eq_affine (a b : ℝ) (k : ℕ) (ω : Ω) :
    D.score a b k ω = -b / (1 - D.propensity k ω) +
      (a / D.propensity k ω + b / (1 - D.propensity k ω)) * D.arm k ω := by
  rcases D.binary k ω with h | h
  · simp [score, observedOutcome, h, div_eq_mul_inv]
  · simp [score, observedOutcome, h, div_eq_mul_inv]

omit [IsProbabilityMeasure μ] in
theorem score_adapted (a b : ℝ) (k : ℕ) :
    StronglyMeasurable[D.filtration (k + 1)] (D.score a b k) := by
  have hA := D.adapted k
  have hP := (D.predictable k).mono (D.filtration.mono k.le_succ)
  unfold score observedOutcome
  exact (((hA.mul stronglyMeasurable_const).add
    ((stronglyMeasurable_const.sub hA).mul stronglyMeasurable_const))).mul
    ((hA.div hP).sub ((stronglyMeasurable_const.sub hA).div (stronglyMeasurable_const.sub hP)))

/-- Conditional mean of the score under uniform overlap. -/
theorem score_condExp (a b : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ ω, δ ≤ D.propensity k ω ∧ δ ≤ 1 - D.propensity k ω) :
    μ[D.score a b k | D.filtration k] =ᵐ[μ] fun _ => a - b := by
  let P := D.propensity k
  let A := D.arm k
  let f (ω : Ω) := -b / (1 - P ω)
  let g (ω : Ω) := a / P ω + b / (1 - P ω)
  have hf : StronglyMeasurable[D.filtration k] f :=
    stronglyMeasurable_const.div (stronglyMeasurable_const.sub (D.predictable k))
  have hg : StronglyMeasurable[D.filtration k] g :=
    (stronglyMeasurable_const.div (D.predictable k)).add
      (stronglyMeasurable_const.div (stronglyMeasurable_const.sub (D.predictable k)))
  have ha : Integrable A μ := by
    refine (integrable_const (1 : ℝ)).mono' ((D.adapted k).mono
      (D.filtration.le (k + 1))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rcases D.binary k ω with h | h <;> simp [A, h]
  have haB (ω : Ω) : |A ω| ≤ 1 := by
    rcases D.binary k ω with h | h <;> simp [A, h]
  have hB (ω : Ω) : |g ω| ≤ |a| / δ + |b| / δ := by
    dsimp [g]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (hδ.trans_le (hP ω).1)]
      exact div_le_div_of_nonneg_left (abs_nonneg a) hδ (hP ω).1
    · rw [abs_div, abs_of_pos (hδ.trans_le (hP ω).2)]
      exact div_le_div_of_nonneg_left (abs_nonneg b) hδ (hP ω).2
  have hfI : Integrable f μ := by
    refine (integrable_const (|b| / δ)).mono' (hf.mono (D.filtration.le k)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      change ‖-b / (1 - P ω)‖ ≤ |b| / δ
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (hδ.trans_le (hP ω).2)]
      exact div_le_div_of_nonneg_left (abs_nonneg b) hδ (hP ω).2
  have hgA : Integrable (g * A) μ := by
    refine (integrable_const (|a| / δ + |b| / δ)).mono'
      ((hg.mono (D.filtration.le k)).mul ((D.adapted k).mono
        (D.filtration.le (k + 1)))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (haB ω)).trans (hB ω)
  have heq : D.score a b k = f + g * A := funext (D.score_eq_affine a b k)
  rw [heq]
  refine (condExp_add hfI hgA (D.filtration k)).trans ?_
  rw [condExp_of_stronglyMeasurable (D.filtration.le k) hf hfI]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hgA ha, D.law k] with ω hω hμ
  change μ[A | D.filtration k] ω = P ω at hμ
  simp only [Pi.add_apply, hω, Pi.mul_apply, hμ, f, g, P]
  have h0 := (D.overlap k ω).1.ne'
  have h1 := sub_ne_zero.mpr (D.overlap k ω).2.ne'
  field_simp
  ring

end Design

omit [IsProbabilityMeasure μ] in
/-- The time-zero assignment probability is one quarter. Subsequently it is three quarters
after a treated assignment and one quarter after a control assignment. -/
noncomputable def switchPropensity (A : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1 / 4
  | k + 1 => fun ω => 1 / 4 + A k ω / 2

omit [IsProbabilityMeasure μ] in
theorem switchPropensity_values {A : ℕ → Ω → ℝ} (hA : ∀ k ω, A k ω = 0 ∨ A k ω = 1)
    (k : ℕ) (ω : Ω) :
    switchPropensity A k ω = 1 / 4 ∨ switchPropensity A k ω = 3 / 4 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    rcases hA k ω with h | h
    · left
      simp [switchPropensity, h]
    · right
      norm_num [switchPropensity, h]

/-- Explicit adaptive design under the corresponding conditional assignment law. -/
noncomputable def switchDesign (ℱ : Filtration ℕ m) (A : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hb : ∀ k ω, A k ω = 0 ∨ A k ω = 1)
    (hlaw : ∀ k, μ[A k | ℱ k] =ᵐ[μ] switchPropensity A k) : Design μ where
  filtration := ℱ
  arm := A
  propensity := switchPropensity A
  adapted := had
  predictable k := by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k => exact stronglyMeasurable_const.add ((had k).div stronglyMeasurable_const)
  binary := hb
  overlap k ω := by
    rcases switchPropensity_values hb k ω with h | h <;> rw [h] <;> norm_num
  law := hlaw

section Worked

namespace Design

variable (D : Design μ)
variable (hswitch : ∀ k ω, D.propensity k ω = 1 / 4 ∨ D.propensity k ω = 3 / 4)

/-- The worked example has potential outcomes `1` and `-1`, so the target is two. -/
noncomputable def workedScore := D.score 1 (-1)

include hswitch in
omit [IsProbabilityMeasure μ] in
theorem workedScore_support (k : ℕ) (ω : Ω) :
    D.workedScore k ω = 4 ∨ D.workedScore k ω = 4 / 3 := by
  rcases hswitch k ω with hP | hP <;> rcases D.binary k ω with hA | hA <;>
    norm_num [workedScore, score, observedOutcome, hP, hA]

/-- The worked contrast's observed score with its population target subtracted. -/
noncomputable def centeredScore (k : ℕ) (ω : Ω) : ℝ := D.workedScore k ω - 2

include hswitch in
omit [IsProbabilityMeasure μ] in
private theorem centeredScore_bound (k : ℕ) (ω : Ω) : |D.centeredScore k ω| ≤ 2 := by
  rcases D.workedScore_support hswitch k ω with h | h <;>
    norm_num [centeredScore, h, abs_of_neg]

omit [IsProbabilityMeasure μ] in
theorem centeredScore_adapted (k : ℕ) :
    StronglyMeasurable[D.filtration (k + 1)] (D.centeredScore k) :=
  (D.score_adapted 1 (-1) k).sub stronglyMeasurable_const

include hswitch in
theorem centeredScore_memLp (k : ℕ) : MemLp (D.centeredScore k) 2 μ := by
  refine (memLp_const (2 : ℝ)).mono' ((D.centeredScore_adapted k).mono
    (D.filtration.le (k + 1))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using D.centeredScore_bound hswitch k ω

include hswitch in
theorem centeredScore_condExp (k : ℕ) :
    μ[D.centeredScore k | D.filtration k] =ᵐ[μ] 0 := by
  have h := D.score_condExp 1 (-1) k (δ := 1 / 4) (by norm_num) (fun ω => by
    rcases hswitch k ω with h | h <;> rw [h] <;> norm_num)
  have hI : Integrable (D.workedScore k) μ := by
    have hi := ((D.centeredScore_memLp hswitch k).integrable (by norm_num)).add
      (integrable_const (2 : ℝ))
    convert hi using 1
    ext ω
    simp [centeredScore]
  change μ[D.workedScore k - (fun _ => (2 : ℝ)) | D.filtration k] =ᵐ[μ] _
  refine (condExp_sub hI (integrable_const _) (D.filtration k)).trans ?_
  rw [condExp_const (D.filtration.le k)]
  filter_upwards [h] with ω hω
  simp only [workedScore, Pi.sub_apply, hω, sub_neg_eq_add, Pi.zero_apply]
  norm_num

include hswitch in
omit [IsProbabilityMeasure μ] in
private theorem centeredScore_square (k : ℕ) (ω : Ω) :
    D.centeredScore k ω ^ 2 = (4 / 3) * D.centeredScore k ω + 4 / 3 := by
  rcases D.workedScore_support hswitch k ω with h | h <;>
    norm_num [centeredScore, h]

include hswitch in
private theorem centeredScore_condExp_sq (k : ℕ) :
    μ[(fun ω => D.centeredScore k ω ^ 2) | D.filtration k] =ᵐ[μ] fun _ => 4 / 3 := by
  simp_rw [D.centeredScore_square hswitch]
  change μ[((4 / 3 : ℝ) • D.centeredScore k) + (fun _ => 4 / 3) | D.filtration k] =ᵐ[μ] _
  refine (condExp_add (((D.centeredScore_memLp hswitch k).integrable
    (by norm_num)).smul (4 / 3 : ℝ)) (integrable_const _) (D.filtration k)).trans ?_
  rw [condExp_const (D.filtration.le k)]
  filter_upwards [condExp_smul (4 / 3 : ℝ) (D.centeredScore k) (D.filtration k),
    D.centeredScore_condExp hswitch k] with ω hω hc
  simp [hω, hc]

include hswitch in
/-- Row obtained by normalizing each centered inverse-propensity score by the square root of
the number of observations. -/
noncomputable def workedRow (n : ℕ) : MartingaleArray.Row μ n where
  filtration := D.filtration
  increment k := (Real.sqrt n)⁻¹ • D.centeredScore k
  adapted k := (D.centeredScore_adapted k).const_smul _
  squareIntegrable k := (D.centeredScore_memLp hswitch k).const_smul _
  centered k := by
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [D.centeredScore_condExp hswitch k] with ω hω
    simp [hω]

theorem workedRow_variance (n k : ℕ) :
    (D.workedRow hswitch n).variance k =ᵐ[μ] fun _ => (4 / 3) / n := by
  have heq : (fun ω => (D.workedRow hswitch n).increment k ω ^ 2) =
      ((Real.sqrt n)⁻¹ ^ 2) • (fun ω => D.centeredScore k ω ^ 2) := by
    ext ω
    simp only [workedRow, Pi.smul_apply, smul_eq_mul, mul_pow]
  unfold MartingaleArray.Row.variance
  rw [heq]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [D.centeredScore_condExp_sq hswitch k] with ω hω
  simp only [workedRow, Pi.smul_apply, smul_eq_mul, hω, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    div_eq_mul_inv, mul_comm]

/-- Both martingale-array conditions are derived from the two possible observed score values.
The bracket is exactly four thirds in every positive-length row. -/
theorem workedRow_stabilizes :
    MartingaleArray.Stabilizes (D.workedRow hswitch) (4 / 3) := by
  constructor
  · refine tendstoInMeasure_of_tendsto_ae (fun n =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (((D.workedRow hswitch n).variance_stronglyMeasurable k).mono
          (D.filtration.le k)).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun k : ℕ =>
      D.workedRow_variance hswitch n k] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change ((4 / 3 : ℝ≥0) : ℝ) = ∑ k ∈ Finset.range n, (D.workedRow hswitch n).variance k ω
    simp_rw [hω n]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hn']
    norm_num
  · intro ε hε
    have hdec : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (2 : ℝ)
    have hzero : ∀ᶠ n in atTop, (D.workedRow hswitch n).lindeberg ε =ᵐ[μ] 0 := by
      filter_upwards [hdec.eventually_lt_const hε] with n hn
      have ht (k : ℕ) : (D.workedRow hswitch n).tail ε k = 0 := by
        have h : (fun ω => if ε < |(D.workedRow hswitch n).increment k ω|
            then (D.workedRow hswitch n).increment k ω ^ 2 else 0) = 0 := by
          ext ω
          have hb : |(D.workedRow hswitch n).increment k ω| ≤ (Real.sqrt n)⁻¹ * 2 := by
            change |(Real.sqrt n)⁻¹ * D.centeredScore k ω| ≤ _
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)]
            exact mul_le_mul_of_nonneg_left (D.centeredScore_bound hswitch k ω) (by positivity)
          simp [not_lt_of_ge ((hb.trans_lt hn).le)]
        rw [MartingaleArray.Row.tail, h, condExp_zero]
      exact Eventually.of_forall fun ω => by simp [MartingaleArray.Row.lindeberg, ht]
    exact TendstoInMeasure.congr' (hzero.mono fun _ h => h.symm) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds))

/-- The sample mean of observable inverse-propensity scores. -/
noncomputable def estimate (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, D.workedScore k ω) / n

/-- Sample second central moment of the observed scores, with a vanishing floor. -/
noncomputable def observedVariance (n : ℕ) (ω : Ω) : ℝ :=
  max ((∑ k ∈ Finset.range n, (D.workedScore k ω - D.estimate n ω) ^ 2) / n)
    ((n : ℝ) + 1)⁻¹

omit [IsProbabilityMeasure μ] in
private theorem estimate_measurable (n : ℕ) : Measurable (D.estimate n) :=
  (Finset.measurable_fun_sum _ fun k _ =>
    ((D.score_adapted 1 (-1) k).mono (D.filtration.le (k + 1))).measurable).div_const _

omit [IsProbabilityMeasure μ] in
private theorem observedVariance_measurable (n : ℕ) : Measurable (D.observedVariance n) := by
  unfold observedVariance
  refine ((Finset.measurable_fun_sum _ fun k _ => ?_).div_const _).max measurable_const
  exact ((((D.score_adapted 1 (-1) k).mono
    (D.filtration.le (k + 1))).measurable).sub (D.estimate_measurable n)).pow_const _

private theorem normalized_estimate_eq (n : ℕ) (ω : Ω) :
    Real.sqrt n * (D.estimate n ω - 2) = (D.workedRow hswitch n).partialSum n ω := by
  by_cases hn : n = 0
  · simp [hn, MartingaleArray.Row.partialSum]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hroot := Real.sq_sqrt (Nat.cast_nonneg n)
  have hrootne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
  simp only [estimate, MartingaleArray.Row.partialSum, workedRow, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, centeredScore, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp
  linear_combination (∑ k ∈ Finset.range n, D.workedScore k ω - (n : ℝ) * 2) * hroot

include hswitch in
theorem worked_limit :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (D.estimate n ω - 2))
      atTop (fun z : ℝ => Real.sqrt (4 / 3) * z) (fun _ => μ) (gaussianReal 0 1) := by
  have hV : NNReal.mk ((Real.sqrt (4 / 3)) ^ 2) (sq_nonneg _) = 4 / 3 :=
    Subtype.ext (show (Real.sqrt (4 / 3)) ^ 2 = 4 / 3 from Real.sq_sqrt (by norm_num))
  have hZ := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt (4 / 3))
  rw [mul_zero, mul_one, hV] at hZ
  exact (MartingaleArray.terminal_tendstoInDistribution _ (D.workedRow_stabilizes hswitch)
    _ hZ).congr (fun n => Eventually.of_forall fun ω => (D.normalized_estimate_eq hswitch n ω).symm)
      EventuallyEq.rfl

include hswitch in
private theorem estimate_consistent :
    TendstoInMeasure μ D.estimate atTop (fun _ => 2) := by
  have hscale : TendstoInMeasure μ (fun n : ℕ => fun _ : Ω => (Real.sqrt n)⁻¹)
      atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) ?_
    exact Eventually.of_forall fun _ => tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hd := (D.worked_limit hswitch).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1 + 2) (by fun_prop) hscale (fun _ => aemeasurable_const)
  let U (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * (Real.sqrt n * (D.estimate n ω - 2)) + 2
  have hD : TendstoInDistribution U atTop (fun _ : ℝ => (2 : ℝ)) (fun _ => μ)
      (gaussianReal 0 1) :=
    hd.congr (fun _ => EventuallyEq.rfl) (Eventually.of_forall fun _ => by simp)
  suffices hU : TendstoInMeasure μ U atTop (fun _ => 2) by
    refine hU.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Eventually.of_forall fun ω => by
      have h : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2
        (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))).ne'
      unfold U
      rw [← mul_assoc, inv_mul_cancel₀ h, one_mul, sub_add_cancel]
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  let A : Set ℝ := {x | ε ≤ dist x 2}
  have hA : IsClosed A := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hNot : (2 : ℝ) ∉ A := by simp [A, hε.not_ge]
  have hF : ((gaussianReal 0 1).map (fun _ : ℝ => (2 : ℝ))) (frontier A) = 0 := by
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ isClosed_frontier.measurableSet]
    exact Set.indicator_of_notMem (fun hz => hNot (hA.frontier_subset hz)) _
  simpa [A, hε.not_ge] using tendsto_measureReal_acceptance hD hA.measurableSet hF

include hswitch in
omit [IsProbabilityMeasure μ] in
private theorem observedVariance_formula (n : ℕ) (hn : 0 < n) (ω : Ω) :
    D.observedVariance n ω =
      max ((16 / 3 - D.estimate n ω) * D.estimate n ω - 16 / 3) ((n : ℝ) + 1)⁻¹ := by
  let u := D.estimate n ω
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hS (k : ℕ) : (D.workedScore k ω - u) ^ 2 =
      (16 / 3 - 2 * u) * D.workedScore k ω + (u ^ 2 - 16 / 3) := by
    rcases D.workedScore_support hswitch k ω with h | h <;> rw [h] <;> ring
  unfold observedVariance
  change max ((∑ k ∈ Finset.range n, (D.workedScore k ω - u) ^ 2) / n) _ = _
  simp_rw [hS]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hnR]
  change max ((16 / 3 - 2 * u) * u + (u ^ 2 - 16 / 3)) _ = max ((16 / 3 - u) * u - 16 / 3) _
  congr 1
  ring

include hswitch in
set_option maxHeartbeats 800000 in
/-- The variance estimate uses the squared realized scores centered by their sample mean. -/
theorem observedVariance_consistent :
    TendstoInMeasure μ D.observedVariance atTop (fun _ => (4 / 3 : ℝ)) := by
  have hfloor : TendstoInMeasure μ (fun n : ℕ => fun _ : Ω => ((n : ℝ) + 1)⁻¹)
      atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) ?_
    exact Eventually.of_forall fun _ =>
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun p : ℝ × ℝ => max ((16 / 3 - p.1) * p.1 - 16 / 3) p.2) := by
    fun_prop
  have ht := tendstoInMeasure_continuousAt_const
    (f := fun p : ℝ × ℝ => max ((16 / 3 - p.1) * p.1 - 16 / 3) p.2)
    (tendstoInMeasure_prod_const (D.estimate_consistent hswitch) hfloor) hc.continuousAt
  have ht' : TendstoInMeasure μ (fun n ω =>
      max ((16 / 3 - D.estimate n ω) * D.estimate n ω - 16 / 3) ((n : ℝ) + 1)⁻¹)
      atTop (fun _ => (4 / 3 : ℝ)) := by
    convert ht using 1
    norm_num
  refine ht'.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact Eventually.of_forall fun ω => (D.observedVariance_formula hswitch n (Nat.zero_lt_of_lt hn) ω).symm

/-- Feasible interval for the treatment-minus-control contrast. -/
noncomputable def feasibleInterval (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  let radius := c * Real.sqrt (D.observedVariance n ω) / Real.sqrt n
  Set.Icc (D.estimate n ω - radius) (D.estimate n ω + radius)

include hswitch in
/-- The feasible interval has asymptotic coverage equal to the central Gaussian mass. -/
theorem feasibleInterval_coverage (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | (2 : ℝ) ∈ D.feasibleInterval c n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  have hσ : Real.sqrt (4 / 3) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hse := tendstoInMeasure_continuousAt_const (f := fun x : ℝ => (Real.sqrt x)⁻¹)
    (D.observedVariance_consistent hswitch)
    ((continuousAt_inv₀ hσ).comp Real.continuous_sqrt.continuousAt)
  have hm (n : ℕ) : AEMeasurable (fun ω => (Real.sqrt (D.observedVariance n ω))⁻¹) μ :=
    ((Real.continuous_sqrt.measurable.comp (D.observedVariance_measurable n)).inv).aemeasurable
  have ht := studentized_contrast_coverage D.estimate
    (fun n ω => Real.sqrt (D.observedVariance n ω)) (fun n => Real.sqrt n) 2
    hσ (D.worked_limit hswitch) hse hm (HasLaw.id (μ := gaussianReal 0 1)) c hc
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  congr 1
  ext ω
  have hN : 0 < Real.sqrt (n : ℝ) := by
    exact Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))
  have hSe : 0 < Real.sqrt (D.observedVariance n ω) := by
    apply Real.sqrt_pos.2
    exact (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).trans_le (le_max_right _ _)
  change (-c ≤ Real.sqrt n * (D.estimate n ω - 2) / Real.sqrt (D.observedVariance n ω) ∧
     Real.sqrt n * (D.estimate n ω - 2) / Real.sqrt (D.observedVariance n ω) ≤ c) ↔
    D.estimate n ω - c * Real.sqrt (D.observedVariance n ω) / Real.sqrt n ≤ 2 ∧
      2 ≤ D.estimate n ω + c * Real.sqrt (D.observedVariance n ω) / Real.sqrt n
  rw [le_div_iff₀ hSe, div_le_iff₀ hSe]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · have hh := (le_div_iff₀ hN).2 (show (D.estimate n ω - 2) * Real.sqrt n ≤
          c * Real.sqrt (D.observedVariance n ω) by simpa [mul_comm] using hu)
      linarith
    · have hh := (le_div_iff₀ hN).2 (show (2 - D.estimate n ω) * Real.sqrt n ≤
          c * Real.sqrt (D.observedVariance n ω) by linarith)
      linarith
  · rintro ⟨hl, hu⟩
    have hl' := (le_div_iff₀ hN).1 (show D.estimate n ω - 2 ≤
      c * Real.sqrt (D.observedVariance n ω) / Real.sqrt n by linarith)
    have hu' := (le_div_iff₀ hN).1 (show 2 - D.estimate n ω ≤
      c * Real.sqrt (D.observedVariance n ω) / Real.sqrt n by linarith)
    constructor <;> linarith

end Design
end Worked

end Econometrics.Statistics.AdaptiveTwoArm
