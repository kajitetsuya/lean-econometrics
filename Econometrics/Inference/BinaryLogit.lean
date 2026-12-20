module

public import Econometrics.Estimation.BinaryLogit
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact fitted likelihood and inference in the two-group logit experiment -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Econometrics.Inference.BinaryLogit

open Econometrics.Estimation.BinaryLogit

abbrev Record := Bool × Bool

/-- The intercept plus a slope multiplying a covariate taking values -1 and 1. -/
def index (θ : ℝ × ℝ) (g : Bool) : ℝ := if g then θ.1 + θ.2 else θ.1 - θ.2

noncomputable def ofIndices (t : Bool → ℝ) : ℝ × ℝ := ((t true + t false)/2, (t true - t false)/2)

@[simp] theorem index_ofIndices (t : Bool → ℝ) (g : Bool) : index (ofIndices t) g = t g := by
  cases g <;> unfold index ofIndices <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

theorem index_injective : Function.Injective index := by
  intro a b h
  have h₁ := congrFun h true
  have h₀ := congrFun h false
  simp [index] at h₁ h₀
  exact Prod.ext (by linarith) (by linarith)

def groupIndicator (g : Bool) (z : Record) : ℝ := if z.1 = g then 1 else 0
def successIndicator (g : Bool) (z : Record) : ℝ := if z.1 = g ∧ z.2 = true then 1 else 0

noncomputable def empirical {Ω R : Type*} (Z : ℕ → Ω → R) (f : R → ℝ)
    (n : ℕ) (ω : Ω) : ℝ := (∑ i ∈ Finset.range n, f (Z i ω)) / n

noncomputable def groupFreq {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) : ℝ :=
  empirical Z (groupIndicator g) n ω

noncomputable def successFreq {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) : ℝ :=
  empirical Z (successIndicator g) n ω

noncomputable def rate {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) : ℝ :=
  successFreq Z n g ω / groupFreq Z n g ω

theorem groupFreq_nonneg {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) :
    0 ≤ groupFreq Z n g ω := by
  apply div_nonneg _ (Nat.cast_nonneg n)
  exact Finset.sum_nonneg fun i _ => by unfold groupIndicator; split <;> norm_num

theorem successFreq_bounds {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) :
    0 ≤ successFreq Z n g ω ∧ successFreq Z n g ω ≤ groupFreq Z n g ω := by
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg n)
    exact Finset.sum_nonneg fun i _ => by unfold successIndicator; split <;> norm_num
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply Finset.sum_le_sum
    intro i _
    rcases Z i ω with ⟨x,y⟩
    cases x <;> cases y <;> cases g <;> norm_num [successIndicator,groupIndicator]

theorem rate_bounds {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) :
    rate Z n g ω ∈ Set.Icc 0 1 := by
  obtain ⟨hs,hsg⟩ := successFreq_bounds Z n g ω
  have hg := groupFreq_nonneg Z n g ω
  refine ⟨div_nonneg hs hg, ?_⟩
  unfold rate
  rcases hg.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    norm_num
  · exact (div_le_one hp).mpr hsg

/-- Normalized log likelihood in its grouped sufficient-statistic form. -/
noncomputable def criterion {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω)
    (θ : ℝ × ℝ) : ℝ :=
  ∑ g, groupFreq Z n g ω * bernoulliCriterion (rate Z n g ω) (logistic (index θ g))

def feasible (K : ℝ) (θ : ℝ × ℝ) : Prop := ∀ g, index θ g ∈ Set.Icc (-K) K

noncomputable def fitProbability {Ω : Type*} (K : ℝ) (Z : ℕ → Ω → Record)
    (n : ℕ) (g : Bool) (ω : Ω) : ℝ :=
  boundedRate (logistic (-K)) (logistic K) (rate Z n g ω)

noncomputable def fit {Ω : Type*} (K : ℝ) (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  ofIndices fun g => logOdds (fitProbability K Z n g ω)

theorem fitProbability_mem {Ω : Type*} {K : ℝ} (hK : 0 ≤ K)
    (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) :
    fitProbability K Z n g ω ∈ Set.Icc (logistic (-K)) (logistic K) :=
  boundedRate_mem (strictMono_logistic.monotone (by linarith))

theorem logistic_index_fit {Ω : Type*} {K : ℝ} (hK : 0 ≤ K)
    (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) :
    logistic (index (fit K Z n ω) g) = fitProbability K Z n g ω := by
  have hp := fitProbability_mem hK Z n g ω
  rw [fit, index_ofIndices]
  exact logistic_logOdds ((logistic_pos _).trans_le hp.1) (hp.2.trans_lt (logistic_lt_one _))

theorem fit_feasible {Ω : Type*} {K : ℝ} (hK : 0 ≤ K)
    (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : feasible K (fit K Z n ω) := by
  intro g
  have hp := fitProbability_mem hK Z n g ω
  rw [← logistic_index_fit hK Z n g ω] at hp
  exact ⟨strictMono_logistic.le_iff_le.mp hp.1, strictMono_logistic.le_iff_le.mp hp.2⟩

/-- This fit attains the actual maximum at every sample, including a sample
with an absent covariate group or an all-zero or all-one outcome group. -/
theorem fit_maximizes {Ω : Type*} {K : ℝ} (hK : 0 ≤ K)
    (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) {θ : ℝ × ℝ} (hθ : feasible K θ) :
    criterion Z n ω θ ≤ criterion Z n ω (fit K Z n ω) := by
  apply Finset.sum_le_sum
  intro g _
  rw [logistic_index_fit hK]
  exact mul_le_mul_of_nonneg_left (boundedRate_maximizes (logistic_pos _) (logistic_lt_one _)
    (rate_bounds Z n g ω).1 (rate_bounds Z n g ω).2
    ⟨strictMono_logistic.monotone (hθ g).1, strictMono_logistic.monotone (hθ g).2⟩)
    (groupFreq_nonneg Z n g ω)

theorem groupFreq_mul_rate {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ) (g : Bool) (ω : Ω) :
    groupFreq Z n g ω * rate Z n g ω = successFreq Z n g ω := by
  unfold rate
  by_cases hg : groupFreq Z n g ω = 0
  · have hs := le_antisymm ((successFreq_bounds Z n g ω).2.trans_eq hg) (successFreq_bounds Z n g ω).1
    simp [hg,hs]
  · field_simp

/-- The grouped criterion is exactly the average log likelihood of the recorded
responses conditional on their covariates. -/
theorem criterion_eq_empirical {Ω : Type*} (Z : ℕ → Ω → Record) (n : ℕ)
    (ω : Ω) (θ : ℝ × ℝ) : criterion Z n ω θ = empirical Z (cellLog index θ) n ω := by
  have hEach (g : Bool) :
      groupFreq Z n g ω * bernoulliCriterion (rate Z n g ω) (logistic (index θ g)) =
      successFreq Z n g ω * Real.log (logistic (index θ g)) +
      (groupFreq Z n g ω - successFreq Z n g ω) * Real.log (1 - logistic (index θ g)) := by
    unfold bernoulliCriterion
    have h := groupFreq_mul_rate Z n g ω
    linear_combination
      (Real.log (logistic (index θ g)) - Real.log (1 - logistic (index θ g))) * h
  unfold criterion
  simp_rw [hEach]
  have hCell (g : Bool) :
      successFreq Z n g ω * Real.log (logistic (index θ g)) +
      (groupFreq Z n g ω - successFreq Z n g ω) * Real.log (1 - logistic (index θ g)) =
      (∑ i ∈ Finset.range n, (successIndicator g (Z i ω) * Real.log (logistic (index θ g)) +
        (groupIndicator g (Z i ω) - successIndicator g (Z i ω)) *
          Real.log (1 - logistic (index θ g)))) / n := by
    unfold groupFreq successFreq empirical
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      div_sub_div_same, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  simp_rw [hCell]
  unfold empirical
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases Z i ω with ⟨x,y⟩
  cases x <;> cases y <;>
    simp [cellLog,bernoulliCriterion,groupIndicator,successIndicator,Fintype.sum_bool]

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → Record}

/-- Each group has probability one half, and at the zero coefficient the
conditional response within each group is a fair binary draw. -/
noncomputable def benchmarkLaw : Measure Record := (4 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure benchmarkLaw where
  measure_univ := by
    rw [benchmarkLaw, Measure.smul_apply, ← Finset.coe_univ,
      Measure.count_apply_finset, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem integral_benchmarkLaw (f : Record → ℝ) :
    ∫ z, f z ∂benchmarkLaw = (1/4) * ∑ z : Record, f z := by
  rw [benchmarkLaw, integral_smul_measure, integral_count, smul_eq_mul]
  norm_num

theorem measurable_empirical {R : Type*} [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {W : ℕ → Ω → R} (hZ : ∀ i, Measurable (W i)) (f : R → ℝ) (n : ℕ) :
    Measurable (empirical W f n) :=
  (Finset.measurable_sum _ fun i _ => (measurable_of_finite f).comp (hZ i)).div_const _

theorem measurable_rate (hZ : ∀ i, Measurable (Z i)) (n : ℕ) (g : Bool) :
    Measurable (rate Z n g) :=
  (measurable_empirical hZ _ _).div (measurable_empirical hZ _ _)

theorem measurable_fit (hZ : ∀ i, Measurable (Z i)) (K : ℝ) (n : ℕ) :
    Measurable (fit K Z n) := by
  have hm (g : Bool) : Measurable (fitProbability K Z n g) :=
    measurable_const.min (measurable_const.max (measurable_rate hZ n g))
  have hl : Measurable logOdds := Real.measurable_log.sub
    (Real.measurable_log.comp (measurable_const.sub measurable_id))
  unfold fit ofIndices
  exact (((hl.comp (hm true)).add (hl.comp (hm false))).div_const _).prodMk
    (((hl.comp (hm true)).sub (hl.comp (hm false))).div_const _)

theorem memLp_record {R : Type*} [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ν : Measure R) [IsFiniteMeasure ν]
    (f : R → ℝ) (p : ℝ≥0∞) : MemLp f p ν := by
  classical
  refine MemLp.of_bound ((measurable_of_finite f).aestronglyMeasurable)
    (∑ z : R, ‖f z‖) (ae_of_all _ fun z => ?_)
  exact Finset.single_le_sum (fun x _ => norm_nonneg (f x)) (Finset.mem_univ z)

omit [IsProbabilityMeasure μ] in
/-- All empirical cell frequencies satisfy a common scalar SLLN under the
actual i.i.d. input law. -/
theorem empirical_tendsto_ae {R : Type*} [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {W : ℕ → Ω → R} {ν : Measure R} [IsProbabilityMeasure ν]
    (hi : iIndepFun W μ) (hLaw : ∀ i, HasLaw (W i) ν μ) (f : R → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empirical W f n ω) atTop (𝓝 (∫ z, f z ∂ν)) := by
  have hm := measurable_of_finite f
  have hh := hi.comp (fun _ => f) (fun _ => hm)
  have hInt := (hLaw 0).integrable_comp ((memLp_record ν f 1).integrable le_rfl)
  have hLLN := strong_law_ae_real (fun i ω => f (W i ω)) hInt
    (fun _ _ hne => hh.indepFun hne) (fun i => ((hLaw i).identDistrib (hLaw 0)).comp hm)
  have hmean := (hLaw 0).integral_comp hm.aestronglyMeasurable
  rw [Function.comp_def] at hmean
  simpa only [empirical, div_eq_mul_inv, mul_comm, hmean] using hLLN

section FiniteSupport

variable {X Θ : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem sum_modelCell (mass : X → ℝ) (hMass : (∑ x, mass x) = 1)
    (index : Θ → X → ℝ) (truth : Θ) :
    (∑ z, modelCell mass index truth z) = 1 := by
  rw [Fintype.sum_prod_type, ← hMass]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool, modelCell, ite_true, Bool.false_eq_true, ite_false]
  ring

noncomputable def finiteLogitLaw (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hMass : (∑ x, mass x) = 1) (index : Θ → X → ℝ) (truth : Θ) : Measure (X × Bool) :=
  (PMF.ofFintype (fun z => ENNReal.ofReal (modelCell mass index truth z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg, sum_modelCell mass hMass index truth, ENNReal.ofReal_one]
    rintro ⟨x,y⟩ _
    cases y <;> simp only [modelCell,ite_true,Bool.false_eq_true,ite_false]
    · exact mul_nonneg (hm x) (sub_nonneg.mpr (logistic_lt_one _).le)
    · exact mul_nonneg (hm x) (logistic_pos _).le)).toMeasure

instance (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x) (hMass : (∑ x, mass x) = 1)
    (index : Θ → X → ℝ) (truth : Θ) : IsProbabilityMeasure (finiteLogitLaw mass hm hMass index truth) := by
  unfold finiteLogitLaw
  infer_instance

theorem integral_finiteLogitLaw (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hMass : (∑ x, mass x) = 1) (index : Θ → X → ℝ) (truth : Θ) (f : X × Bool → ℝ) :
    (∫ z, f z ∂(finiteLogitLaw mass hm hMass index truth)) =
      ∑ z, modelCell mass index truth z * f z := by
  unfold finiteLogitLaw
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [smul_eq_mul,PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  rcases z with ⟨x,y⟩
  cases y <;> simp only [modelCell,ite_true,Bool.false_eq_true,ite_false]
  · exact mul_nonneg (hm x) (sub_nonneg.mpr (logistic_lt_one _).le)
  · exact mul_nonneg (hm x) (logistic_pos _).le

open Classical in
noncomputable def cellIndicator (z : X × Bool) (w : X × Bool) : ℝ := if w = z then 1 else 0

theorem cellIndicator_integral (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hMass : (∑ x, mass x) = 1) (index : Θ → X → ℝ) (truth : Θ) (z : X × Bool) :
    (∫ w, cellIndicator z w ∂(finiteLogitLaw mass hm hMass index truth)) =
      modelCell mass index truth z := by
  classical
  rw [integral_finiteLogitLaw]
  simp [cellIndicator,mul_ite]

/-- The actual finite-support logit observation law supplies the empirical
frequencies for the compact extremum consistency theorem. -/
theorem iid_fit_consistent [MetricSpace Θ] [CompactSpace Θ]
    (mass : X → ℝ) (hm : ∀ x, 0 < mass x) (hMass : (∑ x, mass x) = 1)
    (index : Θ → X → ℝ) (hc : ∀ x, Continuous (index · x)) (hSpan : Function.Injective index)
    (truth : Θ) (W : ℕ → Ω → X × Bool) (hW : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hLaw : ∀ i, HasLaw (W i) (finiteLogitLaw mass (fun x => (hm x).le) hMass index truth) μ)
    (est : ℕ → Ω → Θ)
    (hMax : ∀ n, ∀ᵐ ω ∂μ,
      empirical W (cellLog index truth) n ω ≤ empirical W (cellLog index (est n ω)) n ω) :
    TendstoInMeasure μ est atTop (fun _ => truth) := by
  classical
  let counts (n : ℕ) (ω : Ω) (z : X × Bool) := empirical W (cellIndicator z) n ω
  have he (n : ℕ) (ω : Ω) (θ : Θ) :
      cellCriterion index (counts n ω) θ = empirical W (cellLog index θ) n ω := by
    unfold cellCriterion counts empirical
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [cellIndicator,ite_mul]
  refine consistent_of_cell_frequencies mass hm index hc hSpan truth counts
    (fun n z => measurable_empirical hW _ n) ?_ est ?_
  · rw [ae_all_iff]
    intro z
    simpa only [counts,cellIndicator_integral] using empirical_tendsto_ae hi hLaw (cellIndicator z)
  · intro n
    simpa only [he] using hMax n

end FiniteSupport

theorem groupFreq_tendsto_ae (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => groupFreq Z n g ω) atTop (𝓝 (1/2)) := by
  have h : (∫ z, groupIndicator g z ∂benchmarkLaw) = 1/2 := by
    cases g <;>
      simp only [integral_benchmarkLaw, Fintype.sum_prod_type, Fintype.sum_bool] <;>
      norm_num [groupIndicator]
  simpa only [groupFreq,h] using empirical_tendsto_ae hi hLaw (groupIndicator g)

theorem successFreq_tendsto_ae (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => successFreq Z n g ω) atTop (𝓝 (1/4)) := by
  have h : (∫ z, successIndicator g z ∂benchmarkLaw) = 1/4 := by
    cases g <;>
      simp only [integral_benchmarkLaw, Fintype.sum_prod_type, Fintype.sum_bool] <;>
      norm_num [successIndicator]
  simpa only [successFreq,h] using empirical_tendsto_ae hi hLaw (successIndicator g)

theorem rate_tendsto_ae (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => rate Z n g ω) atTop (𝓝 (1/2)) := by
  filter_upwards [groupFreq_tendsto_ae hi hLaw g, successFreq_tendsto_ae hi hLaw g] with ω hg hs
  change Tendsto ((fun n => successFreq Z n g ω) / (fun n => groupFreq Z n g ω)) atTop _
  simpa only [show (1/4 : ℝ)/(1/2) = 1/2 by norm_num] using hs.div hg (by norm_num)

theorem eventually_rate_interior {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      rate Z n g ω ∈ Set.Ioo (logistic (-K)) (logistic K) := by
  have hl := strictMono_logistic (neg_lt_zero.mpr hK)
  have hh := strictMono_logistic hK
  rw [logistic_zero] at hl hh
  filter_upwards [rate_tendsto_ae hi hLaw g] with ω hω
  exact hω.eventually (Ioo_mem_nhds hl hh)

theorem fitProbability_tendsto_ae {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fitProbability K Z n g ω) atTop (𝓝 (1/2)) := by
  filter_upwards [rate_tendsto_ae hi hLaw g, eventually_rate_interior hK hi hLaw g] with ω ht he
  apply ht.congr'
  exact he.mono fun n hn => (boundedRate_of_mem ⟨hn.1.le,hn.2.le⟩).symm

theorem fit_tendsto_ae {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fit K Z n ω) atTop (𝓝 (0,0)) := by
  have hLog := (hasDerivAt_logOdds (p := 1/2) (by norm_num) (by norm_num)).continuousAt
  have hz : logOdds (1/2) = 0 := by rw [← logistic_zero, logOdds_logistic]
  filter_upwards [fitProbability_tendsto_ae hK hi hLaw true,
    fitProbability_tendsto_ae hK hi hLaw false] with ω h₁ h₀
  have htrue := hLog.tendsto.comp h₁
  have hfalse := hLog.tendsto.comp h₀
  rw [hz] at htrue hfalse
  simpa [fit,ofIndices] using ((htrue.add hfalse).div_const 2).prodMk_nhds
    ((htrue.sub hfalse).div_const 2)

/-- Fitted asymptotic information for the slope after projecting out the
intercept. The reciprocal information is the variance in the slope limit. -/
noncomputable def slopeInformation (K : ℝ) (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : ℝ :=
  let w (g : Bool) := groupFreq Z n g ω * fitProbability K Z n g ω * (1-fitProbability K Z n g ω)
  4 * w true * w false / (w true + w false)

theorem slopeInformation_tendsto_ae {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => slopeInformation K Z n ω) atTop (𝓝 (1/4)) := by
  filter_upwards [groupFreq_tendsto_ae hi hLaw true, groupFreq_tendsto_ae hi hLaw false,
    fitProbability_tendsto_ae hK hi hLaw true, fitProbability_tendsto_ae hK hi hLaw false]
    with ω hg₁ hg₀ hp₁ hp₀
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hw₁ := (hg₁.mul hp₁).mul (hOne.sub hp₁)
  have hw₀ := (hg₀.mul hp₀).mul (hOne.sub hp₀)
  have h := ((hw₁.const_mul 4).mul hw₀).div (hw₁.add hw₀) (by norm_num)
  convert h using 1
  · rfl
  · norm_num

noncomputable def groupScore (g : Bool) (z : Record) : ℝ :=
  successIndicator g z - groupIndicator g z / 2

noncomputable def slopeInfluence (z : Record) : ℝ := 4 * (groupScore true z - groupScore false z)

noncomputable def normalizedScore (Z : ℕ → Ω → Record) (f : Record → ℝ)
    (n : ℕ) (ω : Ω) : ℝ := (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, f (Z i ω)

theorem integral_groupScore (g : Bool) : ∫ z, groupScore g z ∂benchmarkLaw = 0 := by
  cases g <;> simp only [integral_benchmarkLaw, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    norm_num [groupScore, groupIndicator, successIndicator]

theorem integral_slopeInfluence : ∫ z, slopeInfluence z ∂benchmarkLaw = 0 := by
  norm_num [integral_benchmarkLaw, slopeInfluence, groupScore, groupIndicator, successIndicator,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem variance_slopeInfluence : Var[slopeInfluence; benchmarkLaw] = 4 := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, integral_slopeInfluence]
  norm_num [integral_benchmarkLaw, slopeInfluence, groupScore, groupIndicator, successIndicator,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem measurable_normalizedScore (hZ : ∀ i, Measurable (Z i)) (f : Record → ℝ) (n : ℕ) :
    Measurable (normalizedScore Z f n) :=
  (Finset.measurable_sum _ fun i _ => (measurable_of_finite f).comp (hZ i)).const_mul _

/-- A finite-law mean-zero score has its ordinary i.i.d. Gaussian limit. -/
theorem normalizedScore_clt (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (f : Record → ℝ)
    (hf : ∫ x, f x ∂benchmarkLaw = 0) :
    TendstoInDistribution (normalizedScore Z f) atTop (id : ℝ → ℝ) (fun _ => μ)
      (gaussianReal 0 (Var[f; benchmarkLaw]).toNNReal) := by
  let W (i : ℕ) (ω : Ω) := f (Z i ω)
  have hm := measurable_of_finite f
  have hcenter : ∫ ω, W 0 ω ∂μ = 0 := ((hLaw 0).integral_comp hm.aestronglyMeasurable).trans hf
  have hW := (hLaw 0).memLp_fun_comp (memLp_record benchmarkLaw f 2)
  have hvar : Var[W 0; μ] = Var[f; benchmarkLaw] := by
    rw [← covariance_self hW.aemeasurable, ← covariance_self hm.aemeasurable]
    exact (hLaw 0).covariance_fun_comp hm.aemeasurable hm.aemeasurable
  have hWLaw : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (Var[W 0; μ]).toNNReal)
      (gaussianReal 0 (Var[f; benchmarkLaw]).toNNReal) := by rw [hvar]; exact HasLaw.id
  change TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
    ∑ i ∈ Finset.range n, f (Z i ω)) atTop _ _ _
  simpa only [W,hcenter,mul_zero,sub_zero] using
    tendstoInDistribution_inv_sqrt_mul_sum_sub hWLaw hW
      (hi.comp (fun _ => f) (fun _ => hm)) (fun i => ((hLaw i).identDistrib (hLaw 0)).comp hm)

/-- A vanishing probability coefficient times the root-n score is negligible. -/
theorem probability_small_coef_mul_score (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (f : Record → ℝ)
    (hf : ∫ x, f x ∂benchmarkLaw = 0) {a : ℕ → Ω → ℝ}
    (ha : TendstoInMeasure μ a atTop (fun _ => 0)) (hma : ∀ n, AEMeasurable (a n) μ) :
    TendstoInMeasure μ (fun n ω => a n ω * normalizedScore Z f n ω) atTop (fun _ => 0) := by
  have hclt := (normalizedScore_clt hi hLaw f hf).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.2 * z.1) (by fun_prop) ha hma
  have ht : TendstoInDistribution (fun n ω => a n ω * normalizedScore Z f n ω)
      atTop (fun _ : ℝ => (0 : ℝ)) (fun _ => μ)
      (gaussianReal 0 (Var[f; benchmarkLaw]).toNNReal) := by
    simpa only [Function.comp_def, zero_mul] using hclt
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let events : Set ℝ := {u | ε ≤ ‖u‖}
  have hclosed : IsClosed events := isClosed_le continuous_const continuous_norm
  have hzero : (0 : ℝ) ∉ events := by simp [events,hε.not_ge]
  have hb : ((gaussianReal 0 (Var[f; benchmarkLaw]).toNNReal).map
      (fun _ : ℝ => (0 : ℝ))) (frontier events) = 0 := by
    rw [Measure.map_const, measure_univ, one_smul]
    have hsub : frontier events ⊆ events := hclosed.frontier_subset
    rw [Measure.dirac_apply' _ (isClosed_frontier.measurableSet)]
    exact Set.indicator_of_notMem (fun h => hzero (hsub h)) _
  have hp := Econometrics.Statistics.tendsto_measureReal_acceptance ht hclosed.measurableSet hb
  have hEmpty : {ω : ℝ | (0 : ℝ) ∈ events} = ∅ := by
    ext ω
    simp [hzero]
  rw [hEmpty, measureReal_empty] at hp
  change Tendsto (fun n => μ.real {ω | ε ≤ ‖a n ω * normalizedScore Z f n ω‖}) atTop (𝓝 0) at hp
  simpa only [sub_zero] using hp

noncomputable def scoreCoefficient (K : ℝ) (Z : ℕ → Ω → Record)
    (n : ℕ) (g : Bool) (ω : Ω) : ℝ :=
  dslope logOdds (1/2) (fitProbability K Z n g ω) / groupFreq Z n g ω

theorem measurable_fitProbability (hZ : ∀ i, Measurable (Z i)) (K : ℝ) (n : ℕ) (g : Bool) :
    Measurable (fitProbability K Z n g) :=
  measurable_const.min (measurable_const.max (measurable_rate hZ n g))

theorem measurable_scoreCoefficient (hZ : ∀ i, Measurable (Z i))
    (K : ℝ) (n : ℕ) (g : Bool) : Measurable (scoreCoefficient K Z n g) := by
  have hm : Measurable logOdds := Real.measurable_log.sub
    (Real.measurable_log.comp (measurable_const.sub measurable_id))
  have hs : Measurable (dslope logOdds (1/2)) := by
    classical
    rw [show dslope logOdds (1/2) =
        fun x => if x ∈ ({1/2} : Set ℝ) then deriv logOdds (1/2) else slope logOdds (1/2) x from by
      funext x
      simp only [dslope, Function.update_apply, Set.mem_singleton_iff]]
    apply Measurable.ite (measurableSet_singleton (1/2 : ℝ)) measurable_const
    rw [show slope logOdds (1/2) = fun x =>
        (logOdds x - logOdds (1/2)) / (x - 1/2) from funext fun x => slope_def_field _ _ _]
    exact (hm.sub_const (logOdds (1/2))).div (measurable_id.sub_const (1/2 : ℝ))
  exact (hs.comp (measurable_fitProbability hZ K n g)).div (measurable_empirical hZ _ _)

theorem scoreCoefficient_tendsto_ae {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scoreCoefficient K Z n g ω) atTop (𝓝 8) := by
  have hDer := hasDerivAt_logOdds (p := 1/2) (by norm_num) (by norm_num)
  have hLog := continuousAt_dslope_same.mpr hDer.differentiableAt
  have hValue : dslope logOdds (1/2) (1/2) = 4 := by rw [dslope_same,hDer.deriv]; norm_num
  filter_upwards [fitProbability_tendsto_ae hK hi hLaw g, groupFreq_tendsto_ae hi hLaw g]
    with ω hp hg
  have ht := hLog.tendsto.comp hp
  rw [hValue] at ht
  change Tendsto ((dslope logOdds (1/2) ∘ fun n => fitProbability K Z n g ω) /
    (fun n => groupFreq Z n g ω)) atTop _
  simpa only [show (4 : ℝ)/(1/2) = 8 by norm_num] using ht.div hg (by norm_num)

theorem normalizedScore_group_eq (Z : ℕ → Ω → Record)
    {n : ℕ} (hn : n ≠ 0) (g : Bool) (ω : Ω) :
    normalizedScore Z (groupScore g) n ω =
      Real.sqrt n * (successFreq Z n g ω - groupFreq Z n g ω / 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
  have he : (Real.sqrt n)⁻¹ = Real.sqrt n / n := by
    apply (eq_div_iff hn').2
    conv_lhs => enter [2]; rw [← Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), pow_two]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  unfold normalizedScore groupScore successFreq groupFreq empirical
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, he]
  generalize (∑ i ∈ Finset.range n, successIndicator g (Z i ω)) = s
  generalize (∑ i ∈ Finset.range n, groupIndicator g (Z i ω)) = t
  field_simp

theorem eventually_index_score_eq {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (g : Bool) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      Real.sqrt n * index (fit K Z n ω) g =
        scoreCoefficient K Z n g ω * normalizedScore Z (groupScore g) n ω := by
  filter_upwards [eventually_rate_interior hK hi hLaw g, groupFreq_tendsto_ae hi hLaw g]
    with ω hr hg
  have hgp : ∀ᶠ n in atTop, 0 < groupFreq Z n g ω := hg.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hr,hgp,eventually_gt_atTop (0 : ℕ)] with n hrt hgn hn
  have hp : fitProbability K Z n g ω = rate Z n g ω :=
    boundedRate_of_mem ⟨hrt.1.le,hrt.2.le⟩
  have hd : (fitProbability K Z n g ω - 1/2) * dslope logOdds (1/2) (fitProbability K Z n g ω) =
        logOdds (fitProbability K Z n g ω) := by
    have hzero : logOdds (1/2) = 0 := by rw [← logistic_zero, logOdds_logistic]
    simpa only [smul_eq_mul,hzero,sub_zero] using
      sub_smul_dslope logOdds (1/2) (fitProbability K Z n g ω)
  rw [fit,index_ofIndices,← hd,normalizedScore_group_eq Z hn.ne',scoreCoefficient,hp]
  unfold rate
  field_simp

theorem slope_asymptoticallyLinear {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt n * (fit K Z n ω).2 - normalizedScore Z slopeInfluence n ω)
      atTop (fun _ => 0) := by
  classical
  let c (g : Bool) (n : ℕ) (ω : Ω) := scoreCoefficient K Z n g ω
  let S (g : Bool) := normalizedScore Z (groupScore g)
  have hSm (g : Bool) (n : ℕ) := measurable_normalizedScore hZ (groupScore g) n
  have hcm (g : Bool) (n : ℕ) := measurable_scoreCoefficient hZ K n g
  have hProd (g : Bool) : TendstoInMeasure μ (fun n ω => (c g n ω-8)*S g n ω) atTop (fun _ => 0) := by
    have hc : TendstoInMeasure μ (fun n ω => c g n ω - 8) atTop (fun _ => 0) := by
      apply tendstoInMeasure_of_tendsto_ae (fun n => ((hcm g n).sub_const _).aestronglyMeasurable)
      filter_upwards [scoreCoefficient_tendsto_ae hK hi hLaw g] with ω ht
      simpa only [c, sub_self] using ht.sub_const 8
    exact probability_small_coef_mul_score hi hLaw _ (integral_groupScore g) hc
      (fun n => ((hcm g n).sub_const _).aemeasurable)
  let residual (n : ℕ) (ω : Ω) :=
    ((c true n ω-8)*S true n ω - (c false n ω-8)*S false n ω) / 2
  have hRes : TendstoInMeasure μ residual atTop (fun _ => 0) := by
    simpa only [residual, sub_self, zero_div] using
      Econometrics.Statistics.tendstoInMeasure_continuousAt_const
        (Econometrics.Statistics.tendstoInMeasure_prod_const (hProd true) (hProd false))
        (f := fun z : ℝ × ℝ => (z.1-z.2)/2) (by fun_prop)
  let error (n : ℕ) (ω : Ω) :=
    Real.sqrt n * (fit K Z n ω).2 - normalizedScore Z slopeInfluence n ω - residual n ω
  have he : TendstoInMeasure μ error atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      have hR : Measurable (residual n) :=
        ((((hcm true n).sub_const _).mul (hSm true n)).sub
          (((hcm false n).sub_const _).mul (hSm false n))).div_const _
      exact (((measurable_snd.comp (measurable_fit hZ K n)).const_mul _).sub
        (measurable_normalizedScore hZ _ n) |>.sub hR).aestronglyMeasurable
    · filter_upwards [eventually_index_score_eq hK hi hLaw true,
        eventually_index_score_eq hK hi hLaw false] with ω ht hf
      apply tendsto_const_nhds.congr'
      filter_upwards [ht,hf] with n h₁ h₀
      rw [fit,index_ofIndices] at h₁ h₀
      have hS : normalizedScore Z slopeInfluence n ω = 4 * (S true n ω - S false n ω) := by
        unfold S
        unfold normalizedScore slopeInfluence
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
        ring
      unfold error residual
      rw [hS]
      change 0 = Real.sqrt n * ((logOdds (fitProbability K Z n true ω) -
        logOdds (fitProbability K Z n false ω))/2) - 4*(S true n ω-S false n ω) -
        ((c true n ω-8)*S true n ω-(c false n ω-8)*S false n ω)/2
      linarith only [h₁,h₀]
  have hsum := Econometrics.Statistics.tendstoInMeasure_continuousAt_const
    (Econometrics.Statistics.tendstoInMeasure_prod_const he hRes)
    (f := fun z : ℝ × ℝ => z.1+z.2) (by fun_prop)
  simpa only [error, sub_add_cancel, add_zero] using hsum

theorem slope_clt {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (fit K Z n ω).2) atTop
      (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 4) := by
  have hs := normalizedScore_clt hi hLaw slopeInfluence integral_slopeInfluence
  rw [variance_slopeInfluence] at hs
  simp only [Real.toNNReal_ofNat] at hs
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ hs (slope_asymptoticallyLinear hK hi hLaw hZ)
  exact fun n => ((measurable_snd.comp (measurable_fit hZ K n)).const_mul _).aemeasurable

/-- A feasible slope interval defined by its studentized acceptance statistic. -/
noncomputable def slopeInterval (K c : ℝ) (Z : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : Set ℝ :=
  {β | Real.sqrt n * ((fit K Z n ω).2 - β) / (Real.sqrt (slopeInformation K Z n ω))⁻¹
    ∈ Set.Icc (-c) c}

theorem slopeInterval_coverage {K : ℝ} (hK : 0 < K) (hi : iIndepFun Z μ)
    (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ) (hZ : ∀ i, Measurable (Z i))
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | 0 ∈ slopeInterval K c Z n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let σ (n : ℕ) (ω : Ω) := (Real.sqrt (slopeInformation K Z n ω))⁻¹
  have hw (n : ℕ) (g : Bool) : Measurable (fun ω =>
      groupFreq Z n g ω * fitProbability K Z n g ω * (1-fitProbability K Z n g ω)) :=
    ((measurable_empirical hZ _ _).mul (measurable_fitProbability hZ K n g)).mul
      (measurable_const.sub (measurable_fitProbability hZ K n g))
  have hInfo (n : ℕ) : Measurable (slopeInformation K Z n) :=
    (((hw n true).const_mul 4).mul (hw n false)).div ((hw n true).add (hw n false))
  have hσ (n : ℕ) : Measurable (fun ω => (σ n ω)⁻¹) := by
    simpa only [σ,inv_inv,Function.comp_def] using Real.continuous_sqrt.measurable.comp (hInfo n)
  have hRoot : Real.sqrt (1/4) = 2⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have hLim : TendstoInMeasure μ (fun n ω => (σ n ω)⁻¹) atTop (fun _ => (2 : ℝ)⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hσ n).aestronglyMeasurable)
    filter_upwards [slopeInformation_tendsto_ae hK hi hLaw] with ω hω
    simpa only [σ,inv_inv,hRoot,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hω
  have hGauss : HasLaw (fun z : ℝ => 2*z) (gaussianReal 0 4) (gaussianReal 0 1) := by
    have hFour : NNReal.mk ((2 : ℝ)^2) (sq_nonneg _) = (4 : ℝ≥0) := by
      ext
      norm_num
    simpa [hFour] using gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) 2
  have hCLT : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((fit K Z n ω).2-0))
      atTop (fun z : ℝ => 2 * z) (fun _ => μ) (gaussianReal 0 1) := by
    have h := slope_clt hK hi hLaw hZ
    refine ⟨by simpa using h.forall_aemeasurable, hGauss.aemeasurable, ?_⟩
    have hm : (⟨(gaussianReal 0 1).map (fun z : ℝ => 2*z), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 4).map id, inferInstance⟩ := by
      apply Subtype.ext
      simpa using hGauss.map_eq
    rw [hm]
    simpa using h.tendsto
  exact Econometrics.Statistics.studentized_contrast_coverage (fun n ω => (fit K Z n ω).2)
    σ (fun n : ℕ => Real.sqrt n) 0 (by norm_num : (2 : ℝ) ≠ 0) hCLT hLim
    (fun n => (hσ n).aemeasurable) HasLaw.id c hc

end Sampling

end Econometrics.Inference.BinaryLogit
