module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Product-limit survival with discrete right censoring

Failure and censoring times are natural numbers, including zero. A failure tied with
censoring is observed. Each theorem concerns a fixed finite horizon. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Econometrics.Statistics.DiscreteSurvival

/-- The observed time and the indicator that failure is observed. -/
def observe (z : ℕ × ℕ) : ℕ × Bool :=
  (min z.1 z.2, decide (z.1 ≤ z.2))

/-- Membership in the risk set depends only on observed time. -/
def riskSet (k : ℕ) : Set (ℕ × ℕ) := {z | k ≤ (observe z).1}

/-- An observed failure at grid point `k`. -/
def eventSet (k : ℕ) : Set (ℕ × ℕ) :=
  {z | (observe z).1 = k ∧ (observe z).2 = true}

theorem mem_riskSet_iff (k : ℕ) (z : ℕ × ℕ) :
    z ∈ riskSet k ↔ k ≤ z.1 ∧ k ≤ z.2 := by
  simp [riskSet, observe]

theorem mem_eventSet_iff (k : ℕ) (z : ℕ × ℕ) :
    z ∈ eventSet k ↔ z.1 = k ∧ k ≤ z.2 := by
  change min z.1 z.2 = k ∧ decide (z.1 ≤ z.2) = true ↔ _
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨ht, h⟩
    rw [min_eq_left h] at ht
    exact ⟨ht, ht ▸ h⟩
  · rintro ⟨ht, h⟩
    subst k
    exact ⟨min_eq_left h, h⟩

variable (ν : Measure (ℕ × ℕ))

/-- Population fraction still at risk at the start of the interval. -/
noncomputable def risk (k : ℕ) : ℝ := ν.real (riskSet k)

/-- Population fraction with observed failure at this grid point. -/
noncomputable def event (k : ℕ) : ℝ := ν.real (eventSet k)

/-- Latent probability of survival up to the start of grid point `k`. -/
noncomputable def survival (k : ℕ) : ℝ := ν.real {z | k ≤ z.1}

/-- Latent failure mass at grid point `k`. -/
noncomputable def failure (k : ℕ) : ℝ := ν.real {z | z.1 = k}

/-- A product through grid points `0, …, horizon - 1`. Division by a zero
risk count gives zero hazard, so a zero-risk factor equals one. -/
noncomputable def productLimit (r d : ℕ → ℝ) (horizon : ℕ) : ℝ :=
  ∏ k ∈ Finset.range horizon, (1 - d k / r k)

theorem productLimit_zero_risk_step (r d : ℕ → ℝ) (k : ℕ) (h : r k = 0) :
    productLimit r d (k + 1) = productLimit r d k := by
  simp [productLimit, Finset.prod_range_succ, h]

theorem observe_tie (k : ℕ) : observe (k, k) = (k, true) := by
  simp [observe]

private theorem measure_real_inter_eq_mul (h : IndepFun Prod.fst Prod.snd ν)
    (a b : Set ℕ) :
    ν.real (Prod.fst ⁻¹' a ∩ Prod.snd ⁻¹' b) =
      ν.real (Prod.fst ⁻¹' a) * ν.real (Prod.snd ⁻¹' b) := by
  simp only [Measure.real_def, h.measure_inter_preimage_eq_mul a b
    MeasurableSet.of_discrete MeasurableSet.of_discrete, ENNReal.toReal_mul]

theorem risk_eq (h : IndepFun Prod.fst Prod.snd ν) (k : ℕ) :
    risk ν k = survival ν k * ν.real {z : ℕ × ℕ | k ≤ z.2} := by
  rw [risk, show riskSet k = Prod.fst ⁻¹' Ici k ∩ Prod.snd ⁻¹' Ici k from
    Set.ext fun z => mem_riskSet_iff k z]
  exact measure_real_inter_eq_mul ν h _ _

theorem event_eq (h : IndepFun Prod.fst Prod.snd ν) (k : ℕ) :
    event ν k = failure ν k * ν.real {z : ℕ × ℕ | k ≤ z.2} := by
  rw [event, show eventSet k = Prod.fst ⁻¹' ({k} : Set ℕ) ∩ Prod.snd ⁻¹' Ici k from
    Set.ext fun z => mem_eventSet_iff k z]
  exact measure_real_inter_eq_mul ν h _ _

/-- Independent censoring identifies the latent hazard at a grid point with positive risk. -/
theorem hazard_eq (h : IndepFun Prod.fst Prod.snd ν) (k : ℕ) (hr : 0 < risk ν k) :
    event ν k / risk ν k = failure ν k / survival ν k := by
  have hm := risk_eq ν h k
  have hc : ν.real {z : ℕ × ℕ | k ≤ z.2} ≠ 0 := by
    intro hc
    rw [hc, mul_zero] at hm
    exact hr.ne' hm
  rw [event_eq ν h k, hm, mul_div_mul_right _ _ hc]

variable [IsProbabilityMeasure ν]

theorem survival_step (k : ℕ) : survival ν (k + 1) = survival ν k - failure ν k := by
  have hu : {z : ℕ × ℕ | k ≤ z.1} =
      {z | z.1 = k} ∪ {z | k + 1 ≤ z.1} := by
    ext z
    change k ≤ z.1 ↔ z.1 = k ∨ k + 1 ≤ z.1
    omega
  have hd : Disjoint {z : ℕ × ℕ | z.1 = k} {z | k + 1 ≤ z.1} := by
    rw [Set.disjoint_left]
    intro z hz hw
    change z.1 = k at hz
    change k + 1 ≤ z.1 at hw
    omega
  have h := measureReal_union (μ := ν) hd MeasurableSet.of_discrete
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← hu] at h
  unfold survival failure
  linarith

/-- The population product limit recovers latent survival through a fixed finite horizon. -/
theorem population_productLimit (h : IndepFun Prod.fst Prod.snd ν) (horizon : ℕ)
    (hr : ∀ k < horizon, 0 < risk ν k) :
    productLimit (risk ν) (event ν) horizon = survival ν horizon := by
  induction horizon with
  | zero =>
    simp [productLimit, survival]
  | succ k ih =>
    have hk := hr k (Nat.lt_succ_self k)
    have hs : survival ν k ≠ 0 := by
      intro hs
      have he := risk_eq ν h k
      rw [hs, zero_mul] at he
      exact hk.ne' he
    rw [show productLimit (risk ν) (event ν) (k + 1) =
        productLimit (risk ν) (event ν) k * (1 - event ν k / risk ν k) from
      Finset.prod_range_succ _ _, ih (fun j hj => hr j (Nat.lt_succ_of_lt hj)),
      hazard_eq ν h k hk, survival_step ν k]
    field_simp

section Sample

variable {Ω : Type*}



/-- The empirical fraction of records in a set. -/
noncomputable def fraction {R : Type*} (Z : ℕ → Ω → R) (s : Set R) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, s.indicator (1 : R → ℝ) (Z i ω)) / n

/-- The Kaplan–Meier estimator from the first `n` records. Only observable risk and
event indicators enter the estimator. -/
noncomputable def estimate (Z : ℕ → Ω → ℕ × ℕ) (n horizon : ℕ) (ω : Ω) : ℝ :=
  productLimit (fun k => fraction Z (riskSet k) n ω)
    (fun k => fraction Z (eventSet k) n ω) horizon

/-- The estimator applied directly to observed time and failure-indicator records. -/
noncomputable def estimateObserved (W : ℕ → Ω → ℕ × Bool) (n horizon : ℕ) (ω : Ω) : ℝ :=
  productLimit (fun k => fraction W {z | k ≤ z.1} n ω)
    (fun k => fraction W {z | z.1 = k ∧ z.2 = true} n ω) horizon

theorem estimateObserved_eq (Z : ℕ → Ω → ℕ × ℕ) (n horizon : ℕ) (ω : Ω) :
    estimateObserved (fun i => observe ∘ Z i) n horizon ω = estimate Z n horizon ω := by
  simp [estimateObserved, estimate, fraction, riskSet, eventSet, Set.indicator_apply]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem fraction_tendsto (Z : ℕ → Ω → ℕ × ℕ)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) ν μ) (s : Set (ℕ × ℕ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fraction Z s n ω) atTop (𝓝 (ν.real s)) := by
  let f := s.indicator (1 : ℕ × ℕ → ℝ)
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hm : Measurable f := measurable_const.indicator hs
  have hf : Integrable f ν := (integrable_const (1 : ℝ)).indicator hs
  have hh := hi.comp (fun _ => f) (fun _ => hm)
  have hLLN := strong_law_ae_real (fun i ω => f (Z i ω)) ((hLaw 0).integrable_comp hf)
    (fun _ _ hne => hh.indepFun hne) (fun i => ((hLaw i).identDistrib (hLaw 0)).comp hm)
  have hmean := (hLaw 0).integral_comp hm.aestronglyMeasurable
  rw [Function.comp_def, integral_indicator_one hs] at hmean
  simpa only [fraction, hmean] using hLLN

/-- Both empirical risk and empirical observed-event fractions obey the strong law
simultaneously at all grid points. -/
theorem fractions_tendsto (Z : ℕ → Ω → ℕ × ℕ)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) ν μ) :
    ∀ᵐ ω ∂μ, ∀ k,
      Tendsto (fun n => fraction Z (riskSet k) n ω) atTop (𝓝 (risk ν k)) ∧
      Tendsto (fun n => fraction Z (eventSet k) n ω) atTop (𝓝 (event ν k)) := by
  apply ae_all_iff.mpr
  intro k
  filter_upwards [fraction_tendsto ν Z hi hLaw (riskSet k),
    fraction_tendsto ν Z hi hLaw (eventSet k)] with ω hr hd
  exact ⟨hr, hd⟩

/-- Under actual i.i.d. sampling and independent censoring, Kaplan–Meier converges
almost surely to the latent survival at any fixed horizon with positive earlier risk. -/
theorem estimate_tendsto_survival (Z : ℕ → Ω → ℕ × ℕ)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) ν μ)
    (h : IndepFun Prod.fst Prod.snd ν) (horizon : ℕ) (hr : ∀ k < horizon, 0 < risk ν k) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => estimate Z n horizon ω) atTop (𝓝 (survival ν horizon)) := by
  rw [← population_productLimit ν h horizon hr]
  filter_upwards [fractions_tendsto ν Z hi hLaw] with ω hω
  induction horizon with
  | zero => simp [estimate, productLimit]
  | succ k ih =>
    have hratio := (hω k).2.div (hω k).1 (hr k (Nat.lt_succ_self k)).ne'
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hfactor := hone.sub hratio
    have hprod := (ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))).mul hfactor
    simpa only [estimate, productLimit, Finset.prod_range_succ, Pi.div_apply] using hprod

/-- Consistency stated directly for the estimator on the observed sample. -/
theorem estimateObserved_tendsto_survival (Z : ℕ → Ω → ℕ × ℕ)
    (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) ν μ)
    (h : IndepFun Prod.fst Prod.snd ν) (horizon : ℕ) (hr : ∀ k < horizon, 0 < risk ν k) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => estimateObserved (fun i => observe ∘ Z i) n horizon ω)
      atTop (𝓝 (survival ν horizon)) := by
  simpa only [estimateObserved_eq] using estimate_tendsto_survival ν Z hi hLaw h horizon hr

end Sample
end Econometrics.Statistics.DiscreteSurvival
