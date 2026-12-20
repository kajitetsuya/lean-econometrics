module

public import Econometrics.Estimation.Extremum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binary logit with finite covariate support -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Econometrics.Estimation.BinaryLogit

/-- The conditional chance of a positive response at linear index t. -/
noncomputable def logistic (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem logistic_pos (t : ℝ) : 0 < logistic t := by
  unfold logistic
  positivity

theorem logistic_lt_one (t : ℝ) : logistic t < 1 := by
  rw [logistic, div_lt_one (by positivity)]
  linarith

theorem one_sub_logistic (t : ℝ) : 1 - logistic t = 1 / (1 + Real.exp t) := by
  have h : 1 + Real.exp t ≠ 0 := by positivity
  unfold logistic
  field_simp
  ring

theorem strictMono_logistic : StrictMono logistic := by
  intro a b hab
  have he := Real.exp_lt_exp.mpr hab
  rw [logistic, logistic, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem logistic_injective : Function.Injective logistic := strictMono_logistic.injective

@[simp] theorem logistic_zero : logistic 0 = 1/2 := by norm_num [logistic]

theorem continuous_logistic : Continuous logistic := by
  unfold logistic
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun _ => by positivity

/-- Inverse index as a function of the positive-response probability. -/
noncomputable def logOdds (p : ℝ) : ℝ := Real.log p - Real.log (1-p)

@[simp] theorem logOdds_logistic (t : ℝ) : logOdds (logistic t) = t := by
  have h : 1 + Real.exp t ≠ 0 := by positivity
  rw [logOdds, one_sub_logistic, logistic,
    Real.log_div (Real.exp_ne_zero _) h, Real.log_div one_ne_zero h, Real.log_exp, Real.log_one]
  ring

theorem logistic_logOdds {p : ℝ} (hp : 0 < p) (hp' : p < 1) : logistic (logOdds p) = p := by
  have hq : 0 < 1-p := sub_pos.mpr hp'
  simp only [logistic, logOdds, Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have h : 1 + p / (1 - p) ≠ 0 := by positivity
  field_simp
  ring

theorem hasDerivAt_logistic (t : ℝ) :
    HasDerivAt logistic (logistic t * (1-logistic t)) t := by
  have hn : (((fun _ : ℝ => (1 : ℝ)) + Real.exp) t) ≠ 0 := by
    change 1 + Real.exp t ≠ 0
    positivity
  have h := (Real.hasDerivAt_exp t).div
    ((hasDerivAt_const t 1).add (Real.hasDerivAt_exp t)) hn
  convert h using 1
  · rfl
  · change logistic t * (1 - logistic t) =
      (Real.exp t * (1 + Real.exp t) - Real.exp t * (0 + Real.exp t)) / (1 + Real.exp t)^2
    rw [one_sub_logistic, logistic]
    have he : 1 + Real.exp t ≠ 0 := by positivity
    field_simp
    ring

theorem hasDerivAt_logOdds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    HasDerivAt logOdds (1 / (p*(1-p))) p := by
  have hq : 1-p ≠ 0 := (sub_pos.mpr hp').ne'
  have hq' := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
  have h := (Real.hasDerivAt_log hp.ne').sub (hq'.log hq)
  convert h using 1
  · rfl
  · change 1 / (p*(1-p)) = p⁻¹ - (0-1)/(1-p)
    field_simp [hp.ne',hq]
    ring

noncomputable def bernoulliCriterion (rate p : ℝ) : ℝ :=
  rate * Real.log p + (1-rate) * Real.log (1-p)

theorem bernoulliCriterion_logistic (r t : ℝ) :
    bernoulliCriterion r (logistic t) = r*t - Real.log (1 + Real.exp t) := by
  have h : 1 + Real.exp t ≠ 0 := by positivity
  unfold bernoulliCriterion
  rw [one_sub_logistic, logistic, Real.log_div (Real.exp_ne_zero _) h, Real.log_exp,
    Real.log_div one_ne_zero h, Real.log_one]
  ring

/-- The observed response is used in the score, while the Hessian equals the
conditional information term evaluated at the given index. -/
theorem hasDerivAt_criterion (r t : ℝ) :
    HasDerivAt (fun s => bernoulliCriterion r (logistic s)) (r-logistic t) t := by
  simp only [bernoulliCriterion_logistic]
  have hn : (((fun _ : ℝ => (1 : ℝ)) + Real.exp) t) ≠ 0 := by
    change 1 + Real.exp t ≠ 0
    positivity
  have hl := ((hasDerivAt_const t 1).add (Real.hasDerivAt_exp t)).log hn
  convert ((hasDerivAt_id t).const_mul r).sub hl using 1
  · rfl
  · change r - logistic t = r*1 - (0 + Real.exp t)/(1+Real.exp t)
    rw [logistic, mul_one, zero_add]

theorem hasDerivAt_score (r t : ℝ) :
    HasDerivAt (fun s => r-logistic s) (-(logistic t * (1-logistic t))) t := by
  exact (hasDerivAt_logistic t).const_sub r

/-- The tangent bound for the Bernoulli log criterion, including all-zero and
all-one success counts. -/
theorem bernoulliCriterion_gap_le {rate p q : ℝ} (hr : 0 ≤ rate) (hr' : rate ≤ 1)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    bernoulliCriterion rate p - bernoulliCriterion rate q ≤
      (p-q)*(rate-q)/(q*(1-q)) := by
  have hsp : 0 < 1-p := sub_pos.mpr hp'
  have hsq : 0 < 1-q := sub_pos.mpr hq'
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp hq)) hr
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hsp hsq)) (sub_nonneg.mpr hr')
  rw [Real.log_div hp.ne' hq.ne'] at h₁
  rw [Real.log_div hsp.ne' hsq.ne'] at h₂
  have hEq : rate*(p/q-1) + (1-rate)*((1-p)/(1-q)-1) = (p-q)*(rate-q)/(q*(1-q)) := by
    field_simp [hq.ne', hsq.ne']
    ring
  rw [← hEq]
  unfold bernoulliCriterion
  linarith

/-- Interior Bernoulli probability uniquely maximizes its own expected log likelihood. -/
theorem bernoulliCriterion_lt_self {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (hne : q ≠ p) :
    bernoulliCriterion p q < bernoulliCriterion p p := by
  have hsp : 0 < 1-p := sub_pos.mpr hp'
  have hsq : 0 < 1-q := sub_pos.mpr hq'
  have hdiv : q / p ≠ 1 := fun h => hne ((div_eq_one_iff_eq hp.ne').mp h)
  have h₁ := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hq hp) hdiv) hp
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hsq hsp)) hsp.le
  rw [Real.log_div hq.ne' hp.ne'] at h₁
  rw [Real.log_div hsq.ne' hsp.ne'] at h₂
  have hzero : p*(q/p-1) + (1-p)*((1-q)/(1-p)-1) = 0 := by
    field_simp [hp.ne',hsp.ne']
    ring
  unfold bernoulliCriterion
  linarith

section Finite

variable {X Θ : Type*} [Fintype X]

omit [Fintype X] in
/-- The index is identified when its covariate evaluations separate coefficients.
For linear indices this is the spanning condition on the finite feature vectors. -/
theorem identifiable (index : Θ → X → ℝ) (hSpan : Function.Injective index)
    {θ θ' : Θ} (hLaw : ∀ x, logistic (index θ x) = logistic (index θ' x)) : θ = θ' :=
  hSpan (funext fun x => logistic_injective (hLaw x))

noncomputable def populationCriterion (mass : X → ℝ) (index : Θ → X → ℝ)
    (truth θ : Θ) : ℝ :=
  ∑ x, mass x * bernoulliCriterion (logistic (index truth x)) (logistic (index θ x))

theorem populationCriterion_lt (mass : X → ℝ) (hm : ∀ x, 0 < mass x)
    (index : Θ → X → ℝ) (hSpan : Function.Injective index) {truth θ : Θ} (hne : θ ≠ truth) :
    populationCriterion mass index truth θ < populationCriterion mass index truth truth := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, logistic (index θ x) ≠ logistic (index truth x) := by
    by_contra! h
    exact hne (identifiable index hSpan h)
  apply Finset.sum_lt_sum
  · intro y _
    by_cases hy : logistic (index θ y) = logistic (index truth y)
    · rw [hy]
    · exact (mul_lt_mul_of_pos_left (bernoulliCriterion_lt_self
        (logistic_pos _) (logistic_lt_one _) (logistic_pos _) (logistic_lt_one _) hy) (hm y)).le
  · exact ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left (bernoulliCriterion_lt_self
      (logistic_pos _) (logistic_lt_one _) (logistic_pos _) (logistic_lt_one _) hx) (hm x)⟩

/-- The two outcome cells in each covariate group yield exact information equality
in direction v. The same quadratic form is the negative expected Hessian. -/
theorem score_information (mass p v : X → ℝ) :
    (∑ x, mass x * (p x * ((1-p x)*v x)^2 + (1-p x) * ((-p x)*v x)^2)) =
      ∑ x, mass x * (p x * (1-p x)) * (v x)^2 := by
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem information_pos (mass p v : X → ℝ) (hm : ∀ x, 0 < mass x)
    (hp : ∀ x, 0 < p x) (hp' : ∀ x, p x < 1) (hv : ∃ x, v x ≠ 0) :
    0 < ∑ x, mass x * (p x * (1-p x)) * (v x)^2 := by
  obtain ⟨x,hx⟩ := hv
  have h (y : X) : 0 < mass y * (p y * (1 - p y)) :=
    mul_pos (hm y) (mul_pos (hp y) (sub_pos.mpr (hp' y)))
  apply Finset.sum_pos'
  · exact fun y _ => mul_nonneg (h y).le (sq_nonneg _)
  · exact ⟨x, Finset.mem_univ x, mul_pos (h x) (sq_pos_of_ne_zero hx)⟩

noncomputable def cellLog (index : Θ → X → ℝ) (θ : Θ) (z : X × Bool) : ℝ :=
  bernoulliCriterion (if z.2 then 1 else 0) (logistic (index θ z.1))

noncomputable def cellCriterion (index : Θ → X → ℝ) (p : X × Bool → ℝ) (θ : Θ) : ℝ :=
  ∑ z, p z * cellLog index θ z

noncomputable def modelCell (mass : X → ℝ) (index : Θ → X → ℝ) (truth : Θ) (z : X × Bool) : ℝ :=
  mass z.1 * (if z.2 then logistic (index truth z.1) else (1 - logistic (index truth z.1)))

theorem cellCriterion_model (mass : X → ℝ) (index : Θ → X → ℝ) (truth θ : Θ) :
    cellCriterion index (modelCell mass index truth) θ = populationCriterion mass index truth θ := by
  unfold cellCriterion populationCriterion
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool, cellLog, modelCell, ite_true, Bool.false_eq_true, ite_false]
  simp [bernoulliCriterion]
  ring

section Compact

variable [MetricSpace Θ] [CompactSpace Θ]

omit [Fintype X] [CompactSpace Θ] in
theorem continuous_cellLog (index : Θ → X → ℝ) (hc : ∀ x, Continuous (index · x)) (z : X × Bool) :
    Continuous (cellLog index · z) := by
  have he : Continuous (fun θ => 1 + Real.exp (index θ z.1)) :=
    continuous_const.add (Real.continuous_exp.comp (hc _))
  have hl : Continuous (fun θ => Real.log (1 + Real.exp (index θ z.1))) :=
    he.log fun _ => by positivity
  simp only [cellLog, bernoulliCriterion_logistic]
  exact ((hc _).const_mul _).sub hl

omit [CompactSpace Θ] in
theorem continuous_cellCriterion (index : Θ → X → ℝ) (hc : ∀ x, Continuous (index · x))
    (p : X × Bool → ℝ) : Continuous (cellCriterion index p) :=
  continuous_finsetSum _ (fun z _ => (continuous_cellLog index hc z).const_mul _)

theorem separated_populationCriterion (mass : X → ℝ) (hm : ∀ x, 0 < mass x)
    (index : Θ → X → ℝ) (hc : ∀ x, Continuous (index · x))
    (hSpan : Function.Injective index) (truth : Θ) :
    SeparatedMaximum (populationCriterion mass index truth) truth := by
  intro ε hε
  let s : Set Θ := {θ | ε ≤ dist θ truth}
  have hClosed : IsClosed s := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hQ : Continuous (populationCriterion mass index truth) := by
    rw [show populationCriterion mass index truth = cellCriterion index (modelCell mass index truth)
      from funext fun θ => (cellCriterion_model mass index truth θ).symm]
    exact continuous_cellCriterion index hc _
  by_cases hNonempty : s.Nonempty
  · obtain ⟨far,hfar,hmx⟩ := hClosed.isCompact.exists_isMaxOn hNonempty hQ.continuousOn
    have hne : far ≠ truth := by
      intro h
      simp [s,h,hε.not_ge] at hfar
    refine ⟨populationCriterion mass index truth truth - populationCriterion mass index truth far,
      sub_pos.mpr (populationCriterion_lt mass hm index hSpan hne), ?_⟩
    exact fun θ hθ => sub_le_sub_left (hmx hθ) _
  · exact ⟨1,zero_lt_one,fun θ hθ => (hNonempty ⟨θ,hθ⟩).elim⟩

theorem exists_cellLog_bound (index : Θ → X → ℝ) (hc : ∀ x, Continuous (index · x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ z, |cellLog index θ z| ≤ B := by
  have hb (z : X × Bool) : ∃ b : ℝ, 0 ≤ b ∧ ∀ θ, |cellLog index θ z| ≤ b := by
    have h := (isCompact_univ.image (continuous_cellLog index hc z).abs).bddAbove
    obtain ⟨b,hb⟩ := h
    exact ⟨max 0 b, le_max_left _ _, fun θ => (hb ⟨θ, trivial, rfl⟩).trans (le_max_right _ _)⟩
  choose b hnonneg hle using hb
  refine ⟨∑ z, b z, Finset.sum_nonneg (fun z _ => hnonneg z), fun θ z => ?_⟩
  exact (hle z θ).trans (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ z))

omit [CompactSpace Θ] [MetricSpace Θ] in
theorem abs_cellCriterion_sub_le (index : Θ → X → ℝ) {B : ℝ}
    (hB : ∀ θ z, |cellLog index θ z| ≤ B) (p q : X × Bool → ℝ) (θ : Θ) :
    |cellCriterion index p θ - cellCriterion index q θ| ≤ B * ∑ z, |p z-q z| := by
  unfold cellCriterion
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB θ z) (abs_nonneg _)

/-- Compact logit consistency from simultaneous convergence of empirical cell
frequencies. The estimator may be any measurable sample maximizer. -/
theorem consistent_of_cell_frequencies {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (mass : X → ℝ) (hm : ∀ x, 0 < mass x) (index : Θ → X → ℝ) (hc : ∀ x, Continuous (index · x))
    (hSpan : Function.Injective index) (truth : Θ)
    (p : ℕ → Ω → X × Bool → ℝ) (hp : ∀ n z, Measurable (fun ω => p n ω z))
    (hLLN : ∀ᵐ ω ∂μ, ∀ z, Tendsto (fun n => p n ω z) atTop (𝓝 (modelCell mass index truth z)))
    (est : ℕ → Ω → Θ)
    (hFit : ∀ n, ∀ᵐ ω ∂μ, cellCriterion index (p n ω) truth ≤ cellCriterion index (p n ω) (est n ω)) :
    TendstoInMeasure μ est atTop (fun _ => truth) := by
  obtain ⟨B,_,hB⟩ := exists_cellLog_bound index hc
  let U (n : ℕ) (ω : Ω) := B * ∑ z, |p n ω z - modelCell mass index truth z|
  have hUm (n : ℕ) : Measurable (U n) :=
    (Finset.measurable_sum _ (fun z _ => continuous_abs.measurable.comp
      ((hp n z).sub_const (modelCell mass index truth z)))).const_mul _
  have hUae : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 0) := by
    filter_upwards [hLLN] with ω hω
    have ht (z : X × Bool) : Tendsto (fun n => |p n ω z - modelCell mass index truth z|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using ((hω z).sub_const (modelCell mass index truth z)).abs
    simpa [U] using (tendsto_finsetSum Finset.univ (fun z _ => ht z)).const_mul B
  have hU := tendstoInMeasure_of_tendsto_ae (fun n => (hUm n).aestronglyMeasurable) hUae
  have hR : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)
  refine tendstoInMeasure_of_approximate_maximizer (Qn := fun n ω => cellCriterion index (p n ω))
    (U := U) (R := fun _ _ => 0)
    (separated_populationCriterion mass hm index hc hSpan truth) ?_ ?_ hU hR
  · intro n
    exact ae_of_all _ fun ω θ => by
      rw [← cellCriterion_model]
      exact abs_cellCriterion_sub_le index hB _ _ _
  · intro n
    simpa only [add_zero] using hFit n

end Compact

end Finite

/-- Consistency at an interior coefficient rules out boundary maximizers with
probability tending to one. -/
theorem probability_not_interior_tendsto_zero {Ω Θ : Type*} [MeasurableSpace Ω]
    [MetricSpace Θ] {μ : Measure Ω} {K : Set Θ} {truth : Θ} (hTruth : truth ∈ interior K)
    {est : ℕ → Ω → Θ} (hCons : TendstoInMeasure μ est atTop (fun _ => truth)) :
    Tendsto (fun n => μ {ω | est n ω ∉ interior K}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hTruth)
  have hTails := tendstoInMeasure_iff_dist.mp hCons ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTails (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ dist (est n ω) truth
  exact le_of_not_gt fun h => hω (hBall h)

/-- Compact saturated groups can maximize their likelihood by clipping the
empirical success probability to the feasible probability interval. -/
def boundedRate (lo hi rate : ℝ) : ℝ := min hi (max lo rate)

theorem boundedRate_mem {lo hi rate : ℝ} (h : lo ≤ hi) : boundedRate lo hi rate ∈ Set.Icc lo hi :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

theorem boundedRate_of_mem {lo hi rate : ℝ} (h : rate ∈ Set.Icc lo hi) :
    boundedRate lo hi rate = rate := by
  simp [boundedRate, max_eq_right h.1, min_eq_right h.2]

theorem boundedRate_maximizes {lo hi rate p : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) (hp : p ∈ Set.Icc lo hi) :
    bernoulliCriterion rate p ≤ bernoulliCriterion rate (boundedRate lo hi rate) := by
  let q := boundedRate lo hi rate
  have hq : q ∈ Set.Icc lo hi := boundedRate_mem (hp.1.trans hp.2)
  have hpos := hlo.trans_le hq.1
  have hlt := hq.2.trans_lt hhi
  have hBound := bernoulliCriterion_gap_le hr hr' (hlo.trans_le hp.1) (hp.2.trans_lt hhi) hpos hlt
  have hmul : (p-q)*(rate-q) ≤ 0 := by
    by_cases hL : rate < lo
    · have hqL : q = lo := by simp [q,boundedRate,max_eq_left hL.le,min_eq_right (hp.1.trans hp.2)]
      rw [hqL]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1) (sub_nonpos.mpr hL.le)
    · by_cases hH : hi < rate
      · have hqH : q = hi := by
          simp [q,boundedRate,max_eq_right (le_of_not_gt hL),min_eq_left hH.le]
        rw [hqH]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.2) (sub_nonneg.mpr hH.le)
      · rw [show q = rate from boundedRate_of_mem ⟨le_of_not_gt hL,le_of_not_gt hH⟩]
        simp
  exact sub_nonpos.mp (hBound.trans (div_nonpos_of_nonpos_of_nonneg hmul
    (mul_nonneg hpos.le (sub_nonneg.mpr hlt.le))))

end Econometrics.Estimation.BinaryLogit
