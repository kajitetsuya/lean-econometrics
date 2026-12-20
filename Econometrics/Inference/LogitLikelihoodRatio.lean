module

public import Econometrics.Inference.BinaryLogit
public import Econometrics.Statistics.Testing.LikelihoodRatio
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The likelihood ratio for a zero slope in the two-group logit experiment -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal ProbabilityTheory

namespace Econometrics.Inference.BinaryLogit

open Econometrics.Estimation.BinaryLogit

variable {Ω : Type*}

/-- Pooled fraction of successes. -/
noncomputable def pooledRate (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : ℝ :=
  successFreq Z n true ω + successFreq Z n false ω

theorem groupFreq_add (Z : ℕ → Ω → Record) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    groupFreq Z n true ω + groupFreq Z n false ω = 1 := by
  unfold groupFreq empirical
  rw [← add_div, ← Finset.sum_add_distrib]
  have h (i : ℕ) : groupIndicator true (Z i ω) + groupIndicator false (Z i ω) = 1 := by
    cases hg : (Z i ω).1 <;> simp [groupIndicator, hg]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hn)

theorem pooledRate_mem (Z : ℕ → Ω → Record) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    pooledRate Z n ω ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := successFreq_bounds Z n true ω
  have hf := successFreq_bounds Z n false ω
  refine ⟨add_nonneg ht.1 hf.1, ?_⟩
  exact (add_le_add ht.2 hf.2).trans_eq (groupFreq_add Z hn ω)

/-- The zero-slope fit uses the pooled response rate and the same compact index box. -/
noncomputable def restrictedFit (K : ℝ) (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  (logOdds (boundedRate (logistic (-K)) (logistic K) (pooledRate Z n ω)), 0)

theorem index_restrictedFit (K : ℝ) (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) (g : Bool) :
    index (restrictedFit K Z n ω) g = (restrictedFit K Z n ω).1 := by
  cases g <;> simp [index, restrictedFit]

theorem restrictedFit_feasible {K : ℝ} (hK : 0 ≤ K)
    (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : feasible K (restrictedFit K Z n ω) := by
  intro g
  rw [index_restrictedFit]
  have h := boundedRate_mem (rate := pooledRate Z n ω)
    (strictMono_logistic.monotone (show -K ≤ K by linarith))
  have he := logistic_logOdds (lt_of_lt_of_le (logistic_pos (-K)) h.1)
    (lt_of_le_of_lt h.2 (logistic_lt_one K))
  exact ⟨strictMono_logistic.le_iff_le.mp (he ▸ h.1),
    strictMono_logistic.le_iff_le.mp (he ▸ h.2)⟩

theorem criterion_zeroSlope (Z : ℕ → Ω → Record) {n : ℕ} (hn : n ≠ 0) (ω : Ω) (a : ℝ) :
    criterion Z n ω (a, 0) = bernoulliCriterion (pooledRate Z n ω) (logistic a) := by
  have hp := groupFreq_add Z hn ω
  unfold criterion
  rw [Fintype.sum_bool]
  simp only [index, ite_true, Bool.false_eq_true, ite_false, add_zero, sub_zero,
    bernoulliCriterion_logistic]
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, groupFreq_mul_rate, groupFreq_mul_rate]
  unfold pooledRate
  linear_combination -Real.log (1 + Real.exp a) * hp

/-- The pooled fit attains the maximum over all feasible zero-slope coefficients. -/
theorem restrictedFit_maximizes {K : ℝ} (hK : 0 ≤ K) (Z : ℕ → Ω → Record) (n : ℕ)
    (ω : Ω) (a : ℝ) (ha : a ∈ Set.Icc (-K) K) :
    criterion Z n ω (a, 0) ≤ criterion Z n ω (restrictedFit K Z n ω) := by
  by_cases hn : n = 0
  · subst n
    simp [criterion, groupFreq, empirical]
  · have hp := pooledRate_mem Z hn ω
    have hc := boundedRate_mem (rate := pooledRate Z n ω)
      (strictMono_logistic.monotone (show -K ≤ K by linarith))
    have he := logistic_logOdds (lt_of_lt_of_le (logistic_pos (-K)) hc.1)
      (lt_of_le_of_lt hc.2 (logistic_lt_one K))
    rw [criterion_zeroSlope Z hn, restrictedFit, criterion_zeroSlope Z hn, he]
    exact boundedRate_maximizes (logistic_pos (-K)) (logistic_lt_one K) hp.1 hp.2
      ⟨strictMono_logistic.monotone ha.1, strictMono_logistic.monotone ha.2⟩

/-- Twice the difference between the two actual maximized log likelihoods. -/
noncomputable def slopeLikelihoodRatio (K : ℝ) (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : ℝ :=
  2 * n * (criterion Z n ω (fit K Z n ω) - criterion Z n ω (restrictedFit K Z n ω))

theorem slopeLikelihoodRatio_nonneg {K : ℝ} (hK : 0 ≤ K)
    (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) :
    0 ≤ slopeLikelihoodRatio K Z n ω := by
  unfold slopeLikelihoodRatio
  exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
    (sub_nonneg.2 (fit_maximizes hK Z n ω (restrictedFit_feasible hK Z n ω)))

/-- Taylor's mean-value form for the binary log likelihood in its index. -/
theorem bernoulliCriterion_taylor (r u v : ℝ) :
    ∃ c ∈ Set.uIcc u v, bernoulliCriterion r (logistic v) - bernoulliCriterion r (logistic u) =
      (r - logistic u) * (v - u) - (logistic c * (1 - logistic c)) * (v - u) ^ 2 / 2 := by
  by_cases h : u = v
  · subst v
    exact ⟨u, by simp, by simp⟩
  let f := fun x ↦ bernoulliCriterion r (logistic x)
  have hdf : ∀ x, HasDerivAt f (r - logistic x) x := hasDerivAt_criterion r
  have hf : ContDiff ℝ 2 f := by
    have he : f = fun x ↦ r * x - Real.log (1 + Real.exp x) :=
      funext (bernoulliCriterion_logistic r)
    rw [he]
    apply (contDiff_const.mul contDiff_id).sub
    exact (contDiff_const.add Real.contDiff_exp).log (fun _ ↦ by positivity)
  obtain ⟨c, hc, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) h hf.contDiffOn
  refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
  have ht : taylorWithinEval f 1 (Set.uIcc u v) u v =
      f u + (v - u) * (r - logistic u) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, smul_eq_mul,
      (hdf u).hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc h) u Set.left_mem_uIcc)]
  have h₂ : iteratedDeriv 2 f c = -(logistic c * (1 - logistic c)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv f = (fun x ↦ r - logistic x) from funext (fun x ↦ (hdf x).deriv),
      (hasDerivAt_score r c).deriv]
  rw [ht, h₂] at hT
  change f v - f u = _
  norm_num at hT
  linarith

noncomputable def indexCurvatureError (a : ℝ) : ℝ :=
  max |logistic (-a) - 1 / 2| |logistic a - 1 / 2| ^ 2

theorem continuous_indexCurvatureError : Continuous indexCurvatureError := by
  unfold indexCurvatureError
  exact (((continuous_logistic.comp continuous_neg).sub continuous_const).abs.max
    ((continuous_logistic.sub continuous_const).abs)).pow 2

theorem indexCurvatureError_zero : indexCurvatureError 0 = 0 := by
  simp [indexCurvatureError]

private theorem abs_index_curvature_sub_le {a t : ℝ} (ht : |t| ≤ a) :
    |logistic t * (1 - logistic t) - 1 / 4| ≤ indexCurvatureError a := by
  have hl := strictMono_logistic.monotone (abs_le.mp ht).1
  have hu := strictMono_logistic.monotone (abs_le.mp ht).2
  have hb : |logistic t - (1 : ℝ) / 2| ≤
      max |logistic (-a) - 1 / 2| |logistic a - 1 / 2| := by
    apply abs_le.2
    constructor
    · have h := le_trans (neg_le_abs (logistic (-a) - 1 / 2))
        (le_max_left |logistic (-a) - 1 / 2| |logistic a - 1 / 2|)
      linarith
    · have h := le_trans (le_abs_self (logistic a - 1 / 2))
        (le_max_right |logistic (-a) - 1 / 2| |logistic a - 1 / 2|)
      linarith
  rw [show logistic t * (1 - logistic t) - 1 / 4 =
    -(logistic t - 1 / 2)^2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _)]
  unfold indexCurvatureError
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- A uniform centered index expansion with an explicit local curvature error.
The bound holds for every response rate and every index within the given radius. -/
theorem bernoulliCriterion_localQuadratic (r : ℝ) {a t : ℝ} (ht : |t| ≤ a) :
    |bernoulliCriterion r (logistic t) - bernoulliCriterion r (logistic 0) -
      ((r - 1 / 2) * t - t ^ 2 / 8)| ≤ indexCurvatureError a * t ^ 2 / 2 := by
  obtain ⟨c, hc, hC⟩ := bernoulliCriterion_taylor r 0 t
  have hca : |c| ≤ a := by
    have ha := (abs_nonneg t).trans ht
    have ht' := abs_le.mp ht
    apply abs_le.2
    exact ⟨(le_min (by linarith) ht'.1).trans hc.1, hc.2.trans (max_le (by linarith) ht'.2)⟩
  rw [hC, logistic_zero, sub_zero]
  rw [show (r - 1 / 2) * t - logistic c * (1 - logistic c) * t ^ 2 / 2 -
      ((r - 1 / 2) * t - t ^ 2 / 8) =
      -(logistic c * (1 - logistic c) - 1 / 4) * t ^ 2 / 2 by ring,
    abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_index_curvature_sub_le hca) (sq_nonneg _)) (by norm_num)

/-- The doubled contrast from the zero coefficient at an arbitrary feasible fit. -/
noncomputable def doubledLocalCriterion (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω)
    (θ : ℝ × ℝ) : ℝ := 2 * n * (criterion Z n ω θ - criterion Z n ω (0,0))

/-- Local quadratic in the two group indices, each scaled by square root of sample size. -/
noncomputable def indexQuadratic (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) (u : Bool → ℝ) : ℝ :=
  ∑ g, (2 * normalizedScore Z (groupScore g) n ω * u g - u g ^ 2 / 8)

private theorem normalized_groupScore_identity [MeasurableSpace Ω]
    (Z : ℕ → Ω → Record) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) (g : Bool) :
    normalizedScore Z (groupScore g) n ω =
      Real.sqrt n * (groupFreq Z n g ω * (rate Z n g ω - 1 / 2)) := by
  calc
    _ = Real.sqrt n * (successFreq Z n g ω - groupFreq Z n g ω / 2) :=
      normalizedScore_group_eq Z hn g ω
    _ = _ := by
      rw [mul_sub (groupFreq Z n g ω), groupFreq_mul_rate, mul_one_div]

/-- Uniform local remainder bound for a particular sample, expressed in observed
group frequencies and a deterministic curvature error at the index radius. -/
theorem doubledLocalCriterion_indexQuadratic_bound [MeasurableSpace Ω]
    (Z : ℕ → Ω → Record) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) (θ : ℝ × ℝ) {a : ℝ} (ha : ∀ g, |index θ g| ≤ a) :
    |doubledLocalCriterion Z n ω θ -
      indexQuadratic Z n ω (fun g ↦ Real.sqrt n * index θ g)|
      ≤ ∑ g, (groupFreq Z n g ω * indexCurvatureError a +
        |groupFreq Z n g ω - 1 / 2| / 4) * (Real.sqrt n * index θ g) ^ 2 := by
  let f := fun g ↦ groupFreq Z n g ω
  let r := fun g ↦ rate Z n g ω
  let t := index θ
  let δ := indexCurvatureError a
  have hf (g : Bool) : 0 ≤ f g := groupFreq_nonneg Z n g ω
  have hsq (g : Bool) : (Real.sqrt n * t g) ^ 2 = n * (t g) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hbase (g : Bool) : index (0, 0) g = 0 := by cases g <;> simp [index]
  simp only [doubledLocalCriterion, criterion, indexQuadratic, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← mul_sub, hbase]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
  let R := bernoulliCriterion (r g) (logistic (t g)) - bernoulliCriterion (r g) (logistic 0) -
    ((r g - 1 / 2) * t g - t g ^ 2 / 8)
  have he : |R| ≤ δ * t g ^ 2 / 2 := bernoulliCriterion_localQuadratic _ (ha g)
  rw [normalized_groupScore_identity Z hn, hsq]
  change |2 * n * (f g * (bernoulliCriterion (r g) (logistic (t g)) -
      bernoulliCriterion (r g) (logistic 0))) -
    (2 * (Real.sqrt n * (f g * (r g - 1 / 2))) * (Real.sqrt n * t g) -
      n * t g ^ 2 / 8)| ≤ _
  have hsum : 2 * n * (f g * (bernoulliCriterion (r g) (logistic (t g)) -
      bernoulliCriterion (r g) (logistic 0))) -
    (2 * (Real.sqrt n * (f g * (r g - 1 / 2))) * (Real.sqrt n * t g) - n * t g ^ 2 / 8) =
      2 * n * f g * R - (f g - 1 / 2) * n * t g ^ 2 / 4 := by
    unfold R
    have hh := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linear_combination -2 * (f g * (r g - 1 / 2)) * t g * hh
  rw [hsum]
  calc
    _ ≤ |2 * n * f g * R| + |(f g - 1 / 2) * n * t g ^ 2 / 4| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
        (2 * n * f g * R) 0 ((f g - 1 / 2) * n * t g ^ 2 / 4)
    _ ≤ (f g * δ + |f g - 1 / 2| / 4) * (n * t g ^ 2) := by
      have hnonneg : 0 ≤ (2 : ℝ) * n * f g :=
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (hf g)
      have h₁ : |2 * n * f g * R| = 2 * n * f g * |R| := by rw [abs_mul, abs_of_nonneg hnonneg]
      have h₂ : |(f g - 1 / 2) * n * t g ^ 2 / 4| =
          |f g - 1 / 2| * n * t g ^ 2 / 4 := by
        simp only [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          abs_of_nonneg (sq_nonneg (t g)), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [h₁, h₂]
      have hR := mul_le_mul_of_nonneg_left he hnonneg
      linarith

/-- Exact two-group quadratic optimization with both group indices free. -/
theorem indexQuadratic_maximizer (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) (u : Bool → ℝ) :
    indexQuadratic Z n ω u =
      ∑ g, (8 * (normalizedScore Z (groupScore g) n ω) ^ 2 -
        (u g - 8 * normalizedScore Z (groupScore g) n ω) ^ 2 / 8) := by
  unfold indexQuadratic
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Exact local quadratic optimization when the group indices must agree. -/
theorem indexQuadratic_restrictedMaximizer (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) (a : ℝ) :
    let S := normalizedScore Z (groupScore true) n ω + normalizedScore Z (groupScore false) n ω
    indexQuadratic Z n ω (fun _ ↦ a) = 4 * S ^ 2 - (a - 4 * S)^2 / 4 := by
  simp [indexQuadratic]
  ring

section Sampling

open Econometrics.Statistics

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → Record}

private theorem measurable_pooledRate (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    Measurable (pooledRate Z n) :=
  (measurable_empirical hZ _ _).add (measurable_empirical hZ _ _)

private theorem measurable_restrictedFit (hZ : ∀ i, Measurable (Z i)) (K : ℝ) (n : ℕ) :
    Measurable (restrictedFit K Z n) := by
  have hclip : Measurable (fun ω ↦ boundedRate (logistic (-K)) (logistic K) (pooledRate Z n ω)) :=
    measurable_const.min (measurable_const.max (measurable_pooledRate hZ n))
  have hl : Measurable logOdds := Real.measurable_log.sub
    (Real.measurable_log.comp (measurable_const.sub measurable_id))
  exact (hl.comp hclip).prodMk measurable_const

private theorem measurable_index_comp (g : Bool) {T : Ω → ℝ × ℝ} (hT : Measurable T) :
    Measurable (fun z ↦ index (T z) g) := by
  cases g
  · exact hT.fst.sub hT.snd
  · exact hT.fst.add hT.snd

private theorem measurable_criterion_comp {T : Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (n : ℕ) (hT : Measurable T) : Measurable (fun ω ↦ criterion Z n ω (T ω)) := by
  apply Finset.measurable_fun_sum
  intro g _
  let r := rate Z n g
  let t := fun ω ↦ index (T ω) g
  have ht : Measurable t := measurable_index_comp g hT
  have hl : Measurable (fun ω ↦ Real.log (1 + Real.exp (t ω))) :=
    Real.measurable_log.comp ((Real.measurable_exp.comp ht).const_add 1)
  have hlog : Measurable (fun ω ↦ r ω * t ω - Real.log (1 + Real.exp (t ω))) :=
    ((measurable_rate hZ n g).mul ht).sub hl
  simp only [bernoulliCriterion_logistic]
  exact (measurable_empirical hZ (groupIndicator g) n).mul hlog

theorem measurable_slopeLikelihoodRatio (hZ : ∀ i, Measurable (Z i)) (K : ℝ) (n : ℕ) :
    Measurable (slopeLikelihoodRatio K Z n) := by
  exact ((measurable_criterion_comp hZ n (measurable_fit hZ K n)).sub
    (measurable_criterion_comp hZ n (measurable_restrictedFit hZ K n))).const_mul _

private theorem tendstoInMeasure_zero_of_tendstoInDistribution_zero {W : ℕ → Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (H : TendstoInDistribution W atTop (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ μ) ν) :
    TendstoInMeasure μ W atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ ?_
  let A : Set ℝ := {u | ε ≤ ‖u‖}
  have hClosed : IsClosed A := isClosed_le continuous_const continuous_norm
  have hNot : (0 : ℝ) ∉ A := by simp [A, hε.not_ge]
  have hb : (ν.map (fun _ : ℝ ↦ (0 : ℝ))) (frontier A) = 0 := by
    rw [Measure.map_const, measure_univ, one_smul]
    rw [Measure.dirac_apply' _ isClosed_frontier.measurableSet]
    exact Set.indicator_of_notMem (fun hz ↦ hNot (hClosed.frontier_subset hz)) _
  simpa [A, hε.not_ge] using tendsto_measureReal_acceptance H hClosed.measurableSet hb

private theorem probability_small_mul_sq {Y a : ℕ → Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hY : TendstoInDistribution Y atTop id (fun _ ↦ μ) ν)
    (ha : TendstoInMeasure μ a atTop (fun _ ↦ 0)) (hm : ∀ n, AEMeasurable (a n) μ) :
    TendstoInMeasure μ (fun n z ↦ a n z * (Y n z)^2) atTop (fun _ ↦ 0) := by
  apply tendstoInMeasure_zero_of_tendstoInDistribution_zero (ν := ν)
  have h := hY.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1 ^ 2) (by fun_prop) ha hm
  simpa [Function.comp_def] using h

private theorem eventuallyEq_sample_probability {F G : ℕ → Ω → ℝ}
    (h : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, F n z = G n z)
    (hmF : ∀ n, Measurable (F n)) (hmG : ∀ n, Measurable (G n)) :
    TendstoInMeasure μ (fun n z ↦ F n z - G n z) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hmF n).sub (hmG n)).aestronglyMeasurable)
    (h.mono fun z hz ↦ tendsto_const_nhds.congr' (hz.mono fun n h' ↦ by
      change 0 = F n z - G n z
      rw [h', sub_self]))

private theorem probability_congr_ae_eventually {F G : ℕ → Ω → ℝ} {c : ℝ}
    (h : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, F n z = G n z)
    (hmF : ∀ n, Measurable (F n)) (hmG : ∀ n, Measurable (G n))
    (hG : TendstoInMeasure μ G atTop (fun _ ↦ c)) :
    TendstoInMeasure μ F atTop (fun _ ↦ c) := by
  have hh := tendstoInMeasure_continuousAt_const (f := fun p : ℝ × ℝ ↦ p.1 + p.2)
    (tendstoInMeasure_prod_const (eventuallyEq_sample_probability h hmF hmG) hG) (by fun_prop)
  simp only [zero_add] at hh
  exact hh.congr_left fun _ ↦ Eventually.of_forall (fun _ ↦ sub_add_cancel _ _)

theorem pooledRate_tendsto_ae (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ z ∂μ, Tendsto (fun n ↦ pooledRate Z n z) atTop (𝓝 (1/2)) := by
  filter_upwards [successFreq_tendsto_ae hi hLaw true, successFreq_tendsto_ae hi hLaw false]
    with z ht hf
  simpa only [pooledRate, show (1/4 : ℝ) + 1/4 = 1/2 by norm_num] using ht.add hf

private theorem eventually_pooledRate_interior {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop,
      pooledRate Z n z ∈ Set.Ioo (logistic (-K)) (logistic K) := by
  have hl := strictMono_logistic (neg_lt_zero.mpr hK)
  have hu := strictMono_logistic hK
  rw [logistic_zero] at hl hu
  exact (pooledRate_tendsto_ae hi hLaw).mono (fun _ hz ↦ hz.eventually (Ioo_mem_nhds hl hu))

theorem restrictedFit_tendsto_ae {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ z ∂μ, Tendsto (fun n ↦ restrictedFit K Z n z) atTop (𝓝 (0,0)) := by
  have hLog := (hasDerivAt_logOdds (p := 1/2) (by norm_num) (by norm_num)).continuousAt
  have hz : logOdds (1/2) = 0 := by rw [← logistic_zero, logOdds_logistic]
  filter_upwards [pooledRate_tendsto_ae hi hLaw, eventually_pooledRate_interior hK hi hLaw]
    with z hp he
  have h := hLog.tendsto.comp hp
  rw [hz] at h
  have h' : Tendsto (fun n ↦ (restrictedFit K Z n z).1) atTop (𝓝 0) := by
    refine h.congr' (he.mono fun n hr ↦ ?_)
    change logOdds (pooledRate Z n z) =
      logOdds (boundedRate (logistic (-K)) (logistic K) (pooledRate Z n z))
    rw [boundedRate_of_mem ⟨hr.1.le, hr.2.le⟩]
  exact h'.prodMk_nhds tendsto_const_nhds

/-- Score of the common index when the slope is restricted to zero. -/
noncomputable def pooledScore (z : Record) : ℝ := groupScore true z + groupScore false z

private theorem integral_pooledScore : ∫ z, pooledScore z ∂benchmarkLaw = 0 := by
  norm_num [pooledScore, groupScore, successIndicator, groupIndicator, integral_benchmarkLaw,
    Fintype.sum_prod_type, Fintype.sum_bool]

omit [MeasurableSpace Ω] in
private theorem normalizedScore_add (Z : ℕ → Ω → Record) (f g : Record → ℝ)
    (n : ℕ) (z : Ω) :
    normalizedScore Z (fun x ↦ f x + g x) n z =
      normalizedScore Z f n z + normalizedScore Z g n z := by
  simp [normalizedScore, Finset.sum_add_distrib, mul_add]

omit [MeasurableSpace Ω] in
private theorem normalizedScore_mul (Z : ℕ → Ω → Record) (f : Record → ℝ) (c : ℝ)
    (n : ℕ) (z : Ω) :
    normalizedScore Z (fun x ↦ c * f x) n z = c * normalizedScore Z f n z := by
  simp [normalizedScore, ← Finset.mul_sum]
  ring

private theorem normalized_pooledScore_identity (Z : ℕ → Ω → Record) {n : ℕ} (hn : n ≠ 0)
    (z : Ω) :
    normalizedScore Z pooledScore n z = Real.sqrt n * (pooledRate Z n z - 1 / 2) := by
  rw [show pooledScore = (fun x ↦ groupScore true x + groupScore false x) from rfl,
    normalizedScore_add, normalizedScore_group_eq Z hn, normalizedScore_group_eq Z hn]
  unfold pooledRate
  have h := groupFreq_add Z hn z
  linear_combination -Real.sqrt n / 2 * h

private noncomputable def restrictedCoefficient (K : ℝ) (Z : ℕ → Ω → Record)
    (n : ℕ) (z : Ω) : ℝ :=
  dslope logOdds (1 / 2) (boundedRate (logistic (-K)) (logistic K) (pooledRate Z n z))

private theorem measurable_restrictedCoefficient (hZ : ∀ i, Measurable (Z i))
    (K : ℝ) (n : ℕ) : Measurable (restrictedCoefficient K Z n) := by
  have hm : Measurable logOdds := Real.measurable_log.sub
    (Real.measurable_log.comp (measurable_const.sub measurable_id))
  have hs : Measurable (dslope logOdds (1/2)) := by
    classical
    change Measurable (fun x : ℝ ↦ dslope logOdds (1/2) x)
    simp only [dslope, Function.update_apply]
    apply Measurable.ite (measurableSet_singleton (1/2 : ℝ)) measurable_const
    rw [show slope logOdds (1/2) = (fun x ↦
      (logOdds x - logOdds (1/2)) / (x - 1/2)) from
        funext (fun x ↦ slope_def_field logOdds (1/2) x)]
    exact (hm.sub_const (logOdds (1/2))).div (measurable_id.sub_const (1/2 : ℝ))
  exact hs.comp (measurable_const.min (measurable_const.max (measurable_pooledRate hZ n)))

private theorem restrictedCoefficient_tendsto_ae {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ z ∂μ, Tendsto (fun n ↦ restrictedCoefficient K Z n z) atTop (𝓝 4) := by
  have hd := hasDerivAt_logOdds (p := 1/2) (by norm_num) (by norm_num)
  have hc := continuousAt_dslope_same.mpr hd.differentiableAt
  have hv : dslope logOdds (1/2) (1/2) = 4 := by rw [dslope_same, hd.deriv]; norm_num
  filter_upwards [pooledRate_tendsto_ae hi hLaw, eventually_pooledRate_interior hK hi hLaw]
    with z hp he
  have h := hc.tendsto.comp hp
  rw [hv] at h
  exact h.congr' (he.mono fun n hn ↦ by
    simp [restrictedCoefficient, boundedRate_of_mem ⟨hn.1.le, hn.2.le⟩])

private theorem eventually_restricted_index_score_eq {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop, Real.sqrt n * (restrictedFit K Z n z).1 =
      restrictedCoefficient K Z n z * normalizedScore Z pooledScore n z := by
  filter_upwards [eventually_pooledRate_interior hK hi hLaw] with z hz
  filter_upwards [hz, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hl : logOdds (1/2) = 0 := by rw [← logistic_zero, logOdds_logistic]
  have hd : (pooledRate Z n z - 1 / 2) * dslope logOdds (1 / 2) (pooledRate Z n z) =
      logOdds (pooledRate Z n z) := by
    have hh := sub_smul_dslope logOdds (1 / 2) (pooledRate Z n z)
    rw [hl, sub_zero] at hh
    exact hh
  simp only [restrictedFit, restrictedCoefficient, boundedRate_of_mem ⟨hn.1.le, hn.2.le⟩,
    normalized_pooledScore_identity Z hpos.ne', ← hd]
  ring

/-- The unrestricted fitted index is within a vanishing normalized error of
its corresponding quadratic optimizer. -/
theorem indexFit_asymptoticQuadraticOptimizer {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hZ : ∀ i, Measurable (Z i)) (g : Bool) :
    TendstoInMeasure μ (fun (n : ℕ) z ↦ Real.sqrt n * index (fit K Z n z) g -
      8 * normalizedScore Z (groupScore g) n z) atTop (fun _ ↦ 0) := by
  have hm n := measurable_scoreCoefficient hZ K n g
  have hs n := measurable_normalizedScore hZ (groupScore g) n
  have hc : TendstoInMeasure μ (fun n z ↦ scoreCoefficient K Z n g z - 8) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hm n).sub_const 8).aestronglyMeasurable)
      ((scoreCoefficient_tendsto_ae hK hi hLaw g).mono fun _ hz ↦ by simpa using hz.sub_const 8)
  have hp := probability_small_coef_mul_score hi hLaw (groupScore g) (integral_groupScore g)
    hc (fun n ↦ ((hm n).sub_const 8).aemeasurable)
  apply probability_congr_ae_eventually (G := fun n z ↦
    (scoreCoefficient K Z n g z - 8) * normalizedScore Z (groupScore g) n z) ?_ ?_ ?_ hp
  · filter_upwards [eventually_index_score_eq hK hi hLaw g] with z hz
    exact hz.mono fun n hn ↦ by rw [hn]; ring
  · exact fun n ↦ (((measurable_index_comp g (measurable_fit hZ K n)).const_mul _).sub
      ((hs n).const_mul 8))
  · exact fun n ↦ ((hm n).sub_const 8).mul (hs n)

/-- The fitted common index is within a vanishing normalized error of the
quadratic optimizer under the zero-slope restriction. -/
theorem restrictedFit_asymptoticQuadraticOptimizer {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hZ : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ (fun (n : ℕ) z ↦ Real.sqrt n * (restrictedFit K Z n z).1 -
      4 * normalizedScore Z pooledScore n z) atTop (fun _ ↦ 0) := by
  have hm n := measurable_restrictedCoefficient hZ K n
  have hs n := measurable_normalizedScore hZ pooledScore n
  have hc : TendstoInMeasure μ (fun n z ↦ restrictedCoefficient K Z n z - 4) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hm n).sub_const 4).aestronglyMeasurable)
      ((restrictedCoefficient_tendsto_ae hK hi hLaw).mono fun _ hz ↦ by simpa using hz.sub_const 4)
  have hp := probability_small_coef_mul_score hi hLaw pooledScore integral_pooledScore
    hc (fun n ↦ ((hm n).sub_const 4).aemeasurable)
  apply probability_congr_ae_eventually (G := fun n z ↦
    (restrictedCoefficient K Z n z - 4) * normalizedScore Z pooledScore n z) ?_ ?_ ?_ hp
  · filter_upwards [eventually_restricted_index_score_eq hK hi hLaw] with z hz
    exact hz.mono fun n hn ↦ by rw [hn]; ring
  · exact fun n ↦ (((measurable_restrictedFit hZ K n).fst.const_mul _).sub ((hs n).const_mul 4))
  · exact fun n ↦ ((hm n).sub_const 4).mul (hs n)

omit [IsProbabilityMeasure μ] in
private theorem probability_abs_le {Y B : ℕ → Ω → ℝ}
    (hB : TendstoInMeasure μ B atTop (fun _ ↦ 0))
    (h : ∀ᶠ n in atTop, ∀ z, |Y n z| ≤ B n z) :
    TendstoInMeasure μ Y atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_norm.1 hB ε hε) (Eventually.of_forall (fun _ ↦ bot_le)) ?_
  filter_upwards [h] with n hn
  apply measure_mono
  intro z hz
  change ε ≤ ‖Y n z - 0‖ at hz
  change ε ≤ ‖B n z - 0‖
  simp only [sub_zero, Real.norm_eq_abs] at hz ⊢
  exact hz.trans ((hn z).trans (le_abs_self _))

private theorem fitted_localQuadratic_error {T : ℕ → Ω → ℝ × ℝ}
    {ν : Bool → Measure ℝ} [∀ g, IsProbabilityMeasure (ν g)]
    (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hmT : ∀ n, Measurable (T n))
    (hT : ∀ᵐ z ∂μ, Tendsto (fun n ↦ T n z) atTop (𝓝 (0,0)))
    (hRoot : ∀ g : Bool, TendstoInDistribution (fun (n : ℕ) z ↦ Real.sqrt n * index (T n z) g)
      atTop id (fun _ ↦ μ) (ν g)) :
    TendstoInMeasure μ (fun n z ↦ doubledLocalCriterion Z n z (T n z) -
      indexQuadratic Z n z (fun g ↦ Real.sqrt n * index (T n z) g)) atTop (fun _ ↦ 0) := by
  let A : ℕ → Ω → ℝ := fun n z ↦ max |index (T n z) true| |index (T n z) false|
  let err (g : Bool) : ℕ → Ω → ℝ := fun n z ↦ groupFreq Z n g z * indexCurvatureError (A n z) +
    |groupFreq Z n g z - 1 / 2| / 4
  have hmA (n : ℕ) : Measurable (A n) :=
    (continuous_abs.measurable.comp (measurable_index_comp true (hmT n))).max
      (continuous_abs.measurable.comp (measurable_index_comp false (hmT n)))
  have hmErr (g : Bool) (n : ℕ) : Measurable (err g n) := by
    have hg := measurable_empirical hZ (groupIndicator g) n
    exact (hg.mul (continuous_indexCurvatureError.measurable.comp (hmA n))).add
      ((continuous_abs.measurable.comp (hg.sub_const _)).div_const _)
  have hA : ∀ᵐ z ∂μ, Tendsto (fun n ↦ A n z) atTop (𝓝 0) := by
    filter_upwards [hT] with z hz
    have h₁ : Tendsto (fun n ↦ index (T n z) true) atTop (𝓝 0) := by
      simpa [index] using hz.fst_nhds.add hz.snd_nhds
    have h₀ : Tendsto (fun n ↦ index (T n z) false) atTop (𝓝 0) := by
      simpa [index] using hz.fst_nhds.sub hz.snd_nhds
    simpa [A] using h₁.abs.max h₀.abs
  have hErr (g : Bool) : TendstoInMeasure μ (err g) atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmErr g n).aestronglyMeasurable)
    filter_upwards [hA, groupFreq_tendsto_ae hi hLaw g] with z hza hzf
    have hCurv := (continuous_indexCurvatureError.tendsto 0).comp hza
    rw [indexCurvatureError_zero] at hCurv
    simpa [err, Function.comp_def] using
      (hzf.mul hCurv).add ((hzf.sub_const (1 / 2)).abs.div_const 4)
  have hTerm (g : Bool) := probability_small_mul_sq (hRoot g) (hErr g)
    (fun n ↦ (hmErr g n).aemeasurable)
  let B : ℕ → Ω → ℝ := fun n z ↦ ∑ g, err g n z * (Real.sqrt n * index (T n z) g) ^ 2
  have hB : TendstoInMeasure μ B atTop (fun _ ↦ 0) := by
    simpa [B, Fintype.sum_bool, add_comm] using tendstoInMeasure_continuousAt_const
      (f := fun p : ℝ × ℝ ↦ p.1 + p.2) (tendstoInMeasure_prod_const (hTerm true) (hTerm false))
      (by fun_prop)
  apply probability_abs_le hB
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro z
  apply doubledLocalCriterion_indexQuadratic_bound Z hn.ne' z (T n z)
  intro g
  cases g
  · exact le_max_right _ _
  · exact le_max_left _ _

private theorem scaledIndex_limit {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) (g : Bool) :
    TendstoInDistribution (fun (n : ℕ) z ↦ Real.sqrt n * index (fit K Z n z) g)
      atTop id (fun _ ↦ μ) (gaussianReal 0 (Var[(fun z ↦ 8 * groupScore g z); benchmarkLaw]).toNNReal) := by
  have hf : (∫ z, 8 * groupScore g z ∂benchmarkLaw) = 0 := by
    rw [integral_const_mul, integral_groupScore, mul_zero]
  have h₀ := normalizedScore_clt hi hLaw (fun z ↦ 8 * groupScore g z) hf
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id h₀ ?_ (fun n ↦ ?_)
  · change TendstoInMeasure μ (fun (n : ℕ) z ↦ Real.sqrt n * index (fit K Z n z) g -
      normalizedScore Z (fun x ↦ 8 * groupScore g x) n z) atTop (fun _ ↦ 0)
    simp only [normalizedScore_mul]
    exact indexFit_asymptoticQuadraticOptimizer hK hi hLaw hZ g
  · exact ((measurable_index_comp g (measurable_fit hZ K n)).const_mul _).aemeasurable

private theorem scaledRestrictedIndex_limit {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) (g : Bool) :
    TendstoInDistribution (fun (n : ℕ) z ↦ Real.sqrt n * index (restrictedFit K Z n z) g)
      atTop id (fun _ ↦ μ) (gaussianReal 0 (Var[(fun z ↦ 4 * pooledScore z); benchmarkLaw]).toNNReal) := by
  have hf : (∫ z, 4 * pooledScore z ∂benchmarkLaw) = 0 := by
    rw [integral_const_mul, integral_pooledScore, mul_zero]
  have h₀ := normalizedScore_clt hi hLaw (fun z ↦ 4 * pooledScore z) hf
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id h₀ ?_ (fun n ↦ ?_)
  · change TendstoInMeasure μ (fun (n : ℕ) z ↦ Real.sqrt n * index (restrictedFit K Z n z) g -
      normalizedScore Z (fun x ↦ 4 * pooledScore x) n z) atTop (fun _ ↦ 0)
    simp only [normalizedScore_mul, index_restrictedFit]
    exact restrictedFit_asymptoticQuadraticOptimizer hK hi hLaw hZ
  · exact ((measurable_index_comp g (measurable_restrictedFit hZ K n)).const_mul _).aemeasurable

/-- The actual unconstrained and zero-slope fits both admit the uniformly controlled
quadratic approximation at their own local indices. -/
theorem unrestrictedFitted_localQuadratic_error {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ (fun n z ↦ doubledLocalCriterion Z n z (fit K Z n z) -
      indexQuadratic Z n z (fun g ↦ Real.sqrt n * index (fit K Z n z) g)) atTop (fun _ ↦ 0) :=
  fitted_localQuadratic_error hZ hi hLaw (measurable_fit hZ K) (fit_tendsto_ae hK hi hLaw)
    (scaledIndex_limit hK hi hLaw hZ)

theorem restrictedFitted_localQuadratic_error {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ (fun n z ↦ doubledLocalCriterion Z n z (restrictedFit K Z n z) -
      indexQuadratic Z n z (fun g ↦ Real.sqrt n * index (restrictedFit K Z n z) g))
      atTop (fun _ ↦ 0) :=
  fitted_localQuadratic_error hZ hi hLaw (measurable_restrictedFit hZ K)
    (restrictedFit_tendsto_ae hK hi hLaw) (scaledRestrictedIndex_limit hK hi hLaw hZ)

omit [MeasurableSpace Ω] in
private theorem quadraticDifference_eq (Z : ℕ → Ω → Record) (n : ℕ) (z : Ω) :
    (∑ g, 8 * (normalizedScore Z (groupScore g) n z) ^ 2) -
      4 * (normalizedScore Z pooledScore n z)^2 =
      (normalizedScore Z slopeInfluence n z / 2)^2 := by
  have hn : normalizedScore Z slopeInfluence n z =
      4 * (normalizedScore Z (groupScore true) n z - normalizedScore Z (groupScore false) n z) := by
    rw [show slopeInfluence = (fun x ↦ 4 * (groupScore true x - groupScore false x)) from rfl,
      normalizedScore_mul]
    simp only [normalizedScore, Finset.sum_sub_distrib, mul_sub]
  rw [show pooledScore = (fun x ↦ groupScore true x + groupScore false x) from rfl,
    normalizedScore_add, hn, Fintype.sum_bool]
  ring

/-- The difference between the actual maximized likelihood ratio and the
squared normalized efficient slope score vanishes in probability. -/
theorem slopeLikelihoodRatio_scoreError {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ (fun n z ↦ slopeLikelihoodRatio K Z n z -
      (normalizedScore Z slopeInfluence n z / 2)^2) atTop (fun _ ↦ 0) := by
  let u (n : ℕ) (z : Ω) (g : Bool) := Real.sqrt n * index (fit K Z n z) g
  let a (n : ℕ) (z : Ω) := Real.sqrt n * (restrictedFit K Z n z).1
  let A (n : ℕ) (z : Ω) := ∑ g, 8 * (normalizedScore Z (groupScore g) n z) ^ 2
  let B (n : ℕ) (z : Ω) := 4 * (normalizedScore Z pooledScore n z)^2
  have hu := unrestrictedFitted_localQuadratic_error hK hi hLaw hZ
  have ha := restrictedFitted_localQuadratic_error hK hi hLaw hZ
  simp only [index_restrictedFit] at ha
  have hU (g : Bool) := indexFit_asymptoticQuadraticOptimizer hK hi hLaw hZ g
  have hA := restrictedFit_asymptoticQuadraticOptimizer hK hi hLaw hZ
  have hQU : TendstoInMeasure μ (fun n z ↦ indexQuadratic Z n z (u n z) - A n z)
      atTop (fun _ ↦ 0) := by
    have hsmall := tendstoInMeasure_continuousAt_const
      (f := fun p : ℝ × ℝ ↦ -(p.1 ^ 2 / 8 + p.2 ^ 2 / 8))
      (tendstoInMeasure_prod_const (hU false) (hU true)) (by fun_prop)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, neg_zero] at hsmall
    refine hsmall.congr_left fun n ↦ Eventually.of_forall fun z ↦ ?_
    change _ = indexQuadratic Z n z (u n z) - A n z
    rw [indexQuadratic_maximizer]
    simp only [A, u, Fintype.sum_bool]
    ring
  have hQA : TendstoInMeasure μ (fun n z ↦ indexQuadratic Z n z (fun _ ↦ a n z) - B n z)
      atTop (fun _ ↦ 0) := by
    have hsmall := tendstoInMeasure_continuousAt_const (f := fun t : ℝ ↦ -(t^2/4)) hA (by fun_prop)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, neg_zero] at hsmall
    refine hsmall.congr_left fun n ↦ Eventually.of_forall fun z ↦ ?_
    change _ = indexQuadratic Z n z (fun _ ↦ a n z) - B n z
    rw [indexQuadratic_restrictedMaximizer]
    simp only [B, a]
    rw [show pooledScore = (fun x ↦ groupScore true x + groupScore false x) from rfl,
      normalizedScore_add]
    ring
  have h := tendstoInMeasure_continuousAt_const
    (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1 - p.1.2 + p.2.1 - p.2.2)
    (tendstoInMeasure_prod_const (tendstoInMeasure_prod_const hu ha)
      (tendstoInMeasure_prod_const hQU hQA)) (by fun_prop)
  simp only [sub_zero, add_zero] at h
  refine h.congr_left fun n ↦ Eventually.of_forall fun z ↦ ?_
  change (doubledLocalCriterion Z n z (fit K Z n z) - indexQuadratic Z n z (u n z)) -
    (doubledLocalCriterion Z n z (restrictedFit K Z n z) -
      indexQuadratic Z n z (fun _ ↦ a n z)) +
    (indexQuadratic Z n z (u n z) - A n z) -
    (indexQuadratic Z n z (fun _ ↦ a n z) - B n z) =
    slopeLikelihoodRatio K Z n z - (normalizedScore Z slopeInfluence n z / 2)^2
  rw [← quadraticDifference_eq Z n z]
  unfold doubledLocalCriterion slopeLikelihoodRatio A B
  ring

/-- Wilks' rank-one null limit for the actual fitted zero-slope likelihood ratio. -/
theorem slopeLikelihoodRatio_chiSquare {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) :
    TendstoInDistribution (slopeLikelihoodRatio K Z) atTop id (fun _ ↦ μ) (centralChiSquare 1) := by
  have hvar : (Var[slopeInfluence; benchmarkLaw]).toNNReal = 4 := by
    rw [variance_slopeInfluence]
    norm_num
  have hscore : TendstoInDistribution (normalizedScore Z slopeInfluence)
      atTop id (fun _ ↦ μ) (gaussianReal 0 4) := by
    simpa only [hvar] using normalizedScore_clt hi hLaw slopeInfluence integral_slopeInfluence
  let f : ℝ → ℝ := fun x ↦ (x / 2)^2
  have hf : Continuous f := by fun_prop
  have hSquare := hscore.continuous_comp hf
  have hmap : (gaussianReal 0 4).map f = centralChiSquare 1 := by
    rw [centralChiSquare_one]
    have he : f = (fun x : ℝ ↦ x ^ 2) ∘ (fun x : ℝ ↦ x / 2) := rfl
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_div_const]
    have h4 : (4 : ℝ≥0) / NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg (2 : ℝ)) = 1 := by
      apply NNReal.eq
      change (4 : ℝ) / ((2 : ℝ) ^ 2) = 1
      norm_num
    rw [zero_div, h4]
  have hQ : TendstoInDistribution (fun n z ↦ f (normalizedScore Z slopeInfluence n z))
      atTop id (fun _ ↦ μ) (centralChiSquare 1) := by
    refine ⟨hSquare.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have he : (⟨(gaussianReal 0 4).map (f ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(centralChiSquare 1).map id, inferInstance⟩ := by
      apply Subtype.ext
      exact hmap.trans Measure.map_id.symm
    have ht := hSquare.tendsto
    rw [he] at ht
    exact ht
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ id hQ
    (slopeLikelihoodRatio_scoreError hK hi hLaw hZ)
    (fun n ↦ (measurable_slopeLikelihoodRatio hZ K n).aemeasurable)

/-- At a calibrated positive cutoff the rejection probability converges to its
rank-one chi-square tail probability. -/
theorem slopeLikelihoodRatio_rejection {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i))
    {c α : ℝ} (hc : 0 < c) (hCal : (centralChiSquare 1).real (Set.Ioi c) = α) :
    Tendsto (fun n ↦ μ.real {z | c < slopeLikelihoodRatio K Z n z}) atTop (𝓝 α) := by
  have hb : ((centralChiSquare 1).map id) (frontier (Set.Ioi c)) = 0 := by
    rw [Measure.map_id, frontier_Ioi]
    exact centralChiSquare_one_noAtom hc
  have h := tendsto_measureReal_acceptance (slopeLikelihoodRatio_chiSquare hK hi hLaw hZ)
    measurableSet_Ioi hb
  rw [← hCal]
  exact h

/-- Inverting a family whose zero-slope rejection region is the fitted likelihood
ratio test gives the calibrated pointwise coverage limit at zero. -/
theorem slopeLikelihoodRatio_inversion_at_zero {K : ℝ} (hK : 0 < K)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i))
    {c α : ℝ} (hc : 0 < c) (hCal : (centralChiSquare 1).real (Set.Ioi c) = α)
    (reject : ℕ → ℝ → Set Ω)
    (hzero : ∀ n, reject n 0 = {z | c < slopeLikelihoodRatio K Z n z}) :
    Tendsto (fun n ↦ μ.real {z | (0 : ℝ) ∈ invertTests (reject n) z}) atTop (𝓝 (1 - α)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (slopeLikelihoodRatio_rejection hK hi hLaw hZ hc hCal)
  refine ht.congr fun n ↦ ?_
  have hm : MeasurableSet (reject n 0) := by
    rw [hzero n]
    exact measurableSet_lt measurable_const (measurable_slopeLikelihoodRatio hZ K n)
  rw [measureReal_coverage_invertTests μ hm, hzero n]

end Sampling

end Econometrics.Inference.BinaryLogit
