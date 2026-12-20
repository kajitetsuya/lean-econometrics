module

public import Econometrics.Inference.FoldProduct
public import Econometrics.Statistics.Sampling.HeldOutTransport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Feasible inference on an independent evaluation sample

Local derivation for one split. The training and observation spaces may
be arbitrary measurable spaces. Both error bounds are conditional on training.
The oracle LLNs and CLT refer only to the fixed score on the evaluation rows.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open Econometrics.Statistics.HeldOut
open scoped Topology ENNReal ProbabilityTheory
namespace Econometrics.Estimation.CrossFitted.Split
noncomputable section

variable {Ω X T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem transport {P : Measure X} [IsProbabilityMeasure P]
    {R : Measure T} [IsProbabilityMeasure R] {u : Ω → T} {x : Ω → X}
    (hj : HasLaw (fun ω => (u ω, x ω)) (R.prod P) μ)
    {v : T → ℝ} (hv : Measurable v) {A : Set (T × X)} (ha : MeasurableSet A)
    {b c : ℝ} (hc : 0 ≤ c) (ht : R.prod P A ≤ R {t | b < v t} + ENNReal.ofReal c) :
    μ.real {ω | (u ω, x ω) ∈ A} ≤ μ.real {ω | b ≤ |v (u ω)|} + c := by
  let j := fun ω => (u ω, x ω)
  have hm : μ.map j = R.prod P := hj.map_eq
  have htrain : μ.map u = R := by
    change μ.map (Prod.fst ∘ j) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hj.aemeasurable,
      hm, Measure.map_fst_prod, measure_univ, one_smul]
  have he : R {t | b < v t} = μ {ω | b < v (u ω)} := by
    rw [← htrain, Measure.map_apply_of_aemeasurable hj.aemeasurable.fst
      (measurableSet_lt measurable_const hv)]
    rfl
  rw [← hm, Measure.map_apply_of_aemeasurable hj.aemeasurable ha, he] at ht
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) ht).trans ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc]
  exact add_le_add (measureReal_mono (show {ω | b < v (u ω)} ⊆ {ω | b ≤ |v (u ω)|} from
    fun ω h => (le_of_lt (show b < v (u ω) from h)).trans (le_abs_self (v (u ω))))) le_rfl

private def rms {n : ℕ} (d : T → X → ℝ) (z : T × (Fin n → X)) :=
  Real.sqrt ((∑ i, d z.1 (z.2 i) ^ 2) / n)

private theorem rms_tail (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure T) [IsProbabilityMeasure R] {n : ℕ} (hn : n ≠ 0)
    (d : T → X → ℝ) (hd : Measurable (Function.uncurry d)) (hl : ∀ t, MemLp (d t) 2 P)
    (v : T → ℝ) (hv : Measurable v) (hr : ∀ t, (∫ x, d t x ^ 2 ∂P) ≤ v t)
    (ε b : ℝ) (hε : 0 < ε) :
    R.prod (Measure.pi (fun _ : Fin n => P)) {z | ε ≤ |rms d z|} ≤
      R {t | b < v t} + ENNReal.ofReal (b / ε ^ 2) := by
  have hm : Measurable (rms (n := n) d) :=
    Real.continuous_sqrt.measurable.comp ((Finset.measurable_fun_sum _ fun i _ =>
      (hd.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).pow_const
        (2 : ℕ)).div_const _)
  apply joint_tail_le _ _ _ (measurableSet_le measurable_const (continuous_abs.measurable.comp hm)) _
    (measurableSet_lt measurable_const hv)
  intro t ht
  let Q := Measure.pi (fun _ : Fin n => P)
  let f (y : Fin n → X) := (∑ i, d t (y i) ^ 2) / n
  have hi (i : Fin n) : Integrable (fun y : Fin n → X => d t (y i) ^ 2) Q :=
    ((hl t).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)).integrable_sq
  have hf : Integrable f Q := (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  have hn' (y : Fin n → X) : 0 ≤ f y := by unfold f; positivity
  have he (i : Fin n) : (∫ y : Fin n → X, d t (y i) ^ 2 ∂Q) = ∫ x, d t x ^ 2 ∂P := by
    have h : HasLaw (fun y : Fin n → X => y i) P Q :=
      ⟨(measurePreserving_eval (fun _ : Fin n => P) i).measurable.aemeasurable, (measurePreserving_eval (fun _ : Fin n => P) i).map_eq⟩
    exact h.integral_comp (f := fun x => d t x ^ 2) (hl t).integrable_sq.aestronglyMeasurable
  have hmean : (∫ y, f y ∂Q) ≤ b := by
    unfold f
    rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn)]
    exact (hr t).trans (not_lt.mp ht)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn') hf (ε^2)).trans hmean)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  intro y hy
  change ε ≤ |Real.sqrt (f y)| at hy
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hy
  exact (pow_le_pow_left₀ hε.le hy 2).trans_eq (Real.sq_sqrt (hn' y))

def avg (s : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, s i) / n

variable {U : ℕ → Type*} [∀ n, MeasurableSpace (U n)]
  (P : Measure X) [IsProbabilityMeasure P] (R : ∀ n, Measure (U n))
  [∀ n, IsProbabilityMeasure (R n)]
  (u : ∀ n, Ω → U n) (x : ℕ → Ω → ℕ → X)
  (hj : ∀ n, HasLaw (fun ω => (u n ω, fun i : Fin n => x n ω i))
    ((R n).prod (Measure.pi (fun _ : Fin n => P))) μ)
  (d : ∀ n, U n → X → ℝ) (hd : ∀ n, Measurable (Function.uncurry (d n)))
  (hl : ∀ n t, MemLp (d n t) 2 P)
  (v : ∀ n, U n → ℝ) (hv : ∀ n, Measurable (v n))
  (hr : ∀ n t, (∫ z, d n t z ^ 2 ∂P) ≤ v n t)
  (hrisk : TendstoInMeasure μ (fun n ω => v n (u n ω)) atTop (fun _ => 0))
  (a b : ∀ n, U n → ℝ)
  (hbias : ∀ n t, |∫ z, d n t z ∂P| ≤ a n t * b n t)
  (hprod : TendstoInMeasure μ (fun (n : ℕ) ω =>
    Real.sqrt n * (a n (u n ω) * b n (u n ω))) atTop (fun _ => 0))

include hj hd hl hv hr hrisk in
/-- Conditional Markov inequality transfers a random population L² bound
to the empirical error even if the training risk is not uniformly integrable. -/
theorem empirical :
    TendstoInMeasure μ (fun n ω => secondMoment n (fun i => d n (u n ω) (x n ω i)))
      atTop (fun _ => 0) := by
  let m (n : ℕ) (ω : Ω) := secondMoment n (fun i => d n (u n ω) (x n ω i))
  have ht : TendstoInMeasure μ (fun n ω => Real.sqrt (m n ω)) atTop (fun _ => 0) := by
    apply tendstoInMeasure_centered_of_tail _ _ hrisk
    intro n ε c hε hc
    by_cases hn : n = 0
    · subst n
      simp [m, secondMoment, hε.not_ge]
      positivity
    have hm : Measurable (rms (n := n) (d n)) :=
      Real.continuous_sqrt.measurable.comp ((Finset.measurable_fun_sum _ fun i _ =>
        ((hd n).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).pow_const
          (2 : ℕ)).div_const _)
    have h := transport (hj n) (hv n) (measurableSet_le measurable_const (continuous_abs.measurable.comp hm))
      (div_nonneg hc.le (sq_nonneg ε)) (rms_tail P (R n) hn _ (hd n) (hl n) _ (hv n) (hr n) ε c hε)
    have he (ω : Ω) : rms (d n) (u n ω, fun i : Fin n => x n ω i) = Real.sqrt (m n ω) := by
      simp only [rms, m, secondMoment,
        Fin.sum_univ_eq_sum_range (fun i => d n (u n ω) (x n ω i) ^ 2)]
    simpa only [Set.mem_ofPred_eq, Function.comp_apply, he] using h
  have hm (n : ℕ) (ω : Ω) : 0 ≤ m n ω := by unfold m secondMoment; positivity
  simpa only [Real.sq_sqrt (hm _ _), zero_pow (by decide : 2 ≠ 0)] using
    tendstoInMeasure_continuousAt_const (f := fun z : ℝ => z^2) ht
      (continuous_pow 2).continuousAt

include hj hd hl hv hr hrisk hbias hprod in
/-- The normalized average of the score differences is negligible. -/
theorem replacement :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * avg (fun i => d n (u n ω) (x n ω i)) n)
      atTop (fun _ => 0) := by
  let bias (n : ℕ) (ω : Ω) := ∫ z, d n (u n ω) z ∂P
  let m (n : ℕ) (ω : Ω) := avg (fun i => d n (u n ω) (x n ω i)) n
  let center (n : ℕ) (ω : Ω) := m n ω - bias n ω
  have htail (n : ℕ) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
      μ.real {ω | ε ≤ |Real.sqrt n * center n ω|} ≤
        μ.real {ω | c ≤ |v n (u n ω)|} + c / ε^2 := by
    by_cases hn : n = 0
    · subst n
      simp [hε.not_ge]
      positivity
    have hmeas : Measurable (fun z : U n × (Fin n → X) =>
        centeredSum P (d n) n z.1 z.2) := by
      have hb : Measurable (fun t => ∫ z, d n t z ∂P) :=
        (hd n).stronglyMeasurable.integral_prod_right'.measurable
      exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
        ((hd n).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).sub
          (hb.comp measurable_fst))
    have ht := product_centeredSum_tail P (R n) (d n) n hn (hl n) hmeas (v n) (hv n)
      (fun t => (variance_le_expectation_sq (hl n t).aestronglyMeasurable).trans (hr n t)) ε c hε
    have h := transport (hj n) (hv n) (measurableSet_le measurable_const (continuous_abs.measurable.comp hmeas))
      (div_nonneg hc.le (sq_nonneg ε)) ht
    have he (ω : Ω) : centeredSum P (d n) n (u n ω) (fun i => x n ω i) =
        Real.sqrt n * center n ω := by
      simp only [centeredSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => d n (u n ω) (x n ω i)),
        center, m, avg, bias]
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      field_simp
      rw [Real.sq_sqrt hn'.le]
    simpa only [Set.mem_ofPred_eq, Function.comp_apply, he] using h
  have ht := replacement_of_product (μ := μ) (fun _ : Unit => id)
    (fun _ => center) (fun _ => bias) (fun _ n ω => v n (u n ω))
    (fun _ n ω => a n (u n ω)) (fun _ n ω => b n (u n ω))
    (fun _ _ => le_rfl) (fun _ => hrisk) (fun _ => htail)
    (fun _ n ω => hbias n (u n ω)) (fun _ => hprod)
  have he (n : ℕ) (ω : Ω) :
      Real.sqrt n * ((n : ℝ) / n * (center n ω + bias n ω)) = Real.sqrt n * m n ω := by
    by_cases hn : n = 0
    · simp [hn]
    simp [center, div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn)]
  simpa only [id_eq, Fintype.sum_unique, he] using ht

def variance (s : ℕ → ℝ) (n : ℕ) := secondMoment n s - (avg s n)^2

private theorem mean_limit (s t : ℕ → Ω → ℕ → ℝ) (θ : ℝ)
    (hMean : TendstoInMeasure μ (fun n ω => avg (t n ω) n) atTop (fun _ => θ))
    (hR : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * (avg (s n ω) n - avg (t n ω) n)) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => avg (s n ω) n) atTop (fun _ => θ) := by
  have hsmall : TendstoInMeasure μ (fun n ω => avg (s n ω) n - avg (t n ω) n)
      atTop (fun _ => 0) := by
    have hinv : TendstoInMeasure μ (fun (n : ℕ) _ => (Real.sqrt n)⁻¹) atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
    have he (n : ℕ) (ω : Ω) : (Real.sqrt n)⁻¹ * (Real.sqrt n *
        (avg (s n ω) n - avg (t n ω) n)) = avg (s n ω) n - avg (t n ω) n := by
      by_cases hn : n = 0
      · simp [hn, avg]
      exact inv_mul_cancel_left₀ (by positivity) _
    simpa only [he, zero_mul] using tendstoInMeasure_continuousAt_const
      (f := fun p : ℝ × ℝ => p.1 * p.2) (tendstoInMeasure_prod_const hinv hR)
      (continuous_fst.mul continuous_snd).continuousAt
  have hm : TendstoInMeasure μ (fun n ω => avg (s n ω) n) atTop (fun _ => θ) := by
    simpa only [sub_add_cancel, zero_add] using tendstoInMeasure_continuousAt_const
      (f := fun p : ℝ × ℝ => p.1 + p.2) (tendstoInMeasure_prod_const hsmall hMean)
      (continuous_fst.add continuous_snd).continuousAt
  exact hm

private theorem variance_limit (s t : ℕ → Ω → ℕ → ℝ) (θ σ : ℝ)
    (hMean : TendstoInMeasure μ (fun n ω => avg (t n ω) n) atTop (fun _ => θ))
    (hSecond : TendstoInMeasure μ (fun n ω => secondMoment n (t n ω))
      atTop (fun _ => σ^2 + θ^2))
    (hR : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * (avg (s n ω) n - avg (t n ω) n)) atTop (fun _ => 0))
    (hE : TendstoInMeasure μ (fun n ω => secondMoment n (fun i => s n ω i - t n ω i))
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => variance (s n ω) n) atTop (fun _ => σ^2) := by
  have hm := mean_limit s t θ hMean hR
  have hs := tendstoInMeasure_fittedSecondMoment s t _ hSecond hE
  let f (p : ℝ × ℝ) := p.1 - p.2^2
  have hc : Continuous f := by unfold f; fun_prop
  have h := tendstoInMeasure_continuousAt_const (f := f) (tendstoInMeasure_prod_const hs hm)
    hc.continuousAt
  have he : f (σ^2 + θ^2, θ) = σ^2 := add_sub_cancel_right _ _
  rw [he] at h
  exact h

include hj hv hrisk hprod in
/-- The estimator and variance use only the fitted scores. The oracle LLNs
and CLT are inputs, while normalized replacement, variance consistency and
pointwise studentized coverage are conclusions. -/
theorem feasible (fit : ∀ n, U n → X → ℝ) (oracle : X → ℝ)
    (hf : ∀ n, Measurable (Function.uncurry (fit n))) (ho : Measurable oracle)
    (hu : ∀ n, Measurable (u n)) (hx : ∀ n i, Measurable (fun ω => x n ω i))
    (hL : ∀ n t, MemLp (fun z => fit n t z - oracle z) 2 P)
    (hRisk : ∀ n t, (∫ z, (fit n t z - oracle z)^2 ∂P) ≤ v n t)
    (hBias : ∀ n t, |∫ z, fit n t z - oracle z ∂P| ≤ a n t * b n t)
    (θ σ : ℝ) (hσ : 0 < σ) (c : ℝ) (hc : 0 ≤ c)
    (hMean : TendstoInMeasure μ (fun n ω => avg (fun i => oracle (x n ω i)) n)
      atTop (fun _ => θ))
    (hSecond : TendstoInMeasure μ (fun n ω => secondMoment n (fun i => oracle (x n ω i)))
      atTop (fun _ => σ^2 + θ^2))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n * (avg (fun i => oracle (x n ω i)) n - θ))
      atTop (fun y : ℝ => σ*y) (fun _ => μ) (gaussianReal 0 1)) :
    let s (n : ℕ) (ω : Ω) (i : ℕ) := fit n (u n ω) (x n ω i)
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * (avg (s n ω) n - avg (fun i => oracle (x n ω i)) n))
      atTop (fun _ => 0) ∧
    TendstoInMeasure μ (fun n ω => variance (s n ω) n) atTop (fun _ => σ^2) ∧
    Tendsto (fun (n : ℕ) => μ.real {ω |
      Real.sqrt n * (avg (s n ω) n - θ) / Real.sqrt (variance (s n ω) n) ∈ Set.Icc (-c) c})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let s (n : ℕ) (ω : Ω) (i : ℕ) := fit n (u n ω) (x n ω i)
  let t (n : ℕ) (ω : Ω) (i : ℕ) := oracle (x n ω i)
  let e (n : ℕ) (w : U n) (z : X) := fit n w z - oracle z
  have he (n : ℕ) : Measurable (Function.uncurry (e n)) :=
    (hf n).sub (ho.comp measurable_snd)
  have hR : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * (avg (s n ω) n - avg (t n ω) n)) atTop (fun _ => 0) := by
    simpa only [s, t, e, avg, Finset.sum_sub_distrib, sub_div] using
      replacement P R u x hj e he hL v hv hRisk hrisk a b hBias hprod
  have hE := empirical P R u x hj e he hL v hv hRisk hrisk
  have hV := variance_limit s t θ σ hMean hSecond hR hE
  refine ⟨hR, hV, ?_⟩
  have hsm (n i : ℕ) : Measurable (fun ω => s n ω i) :=
    (hf n).comp ((hu n).prodMk (hx n i))
  have hm (n : ℕ) : Measurable (fun ω => avg (s n ω) n) :=
    (Finset.measurable_fun_sum _ fun i _ => hsm n i).div_const _
  have hv' (n : ℕ) : Measurable (fun ω => variance (s n ω) n) :=
    ((Finset.measurable_fun_sum _ fun i _ =>
      (hsm n i).pow_const (2 : ℕ)).div_const _).sub ((hm n).pow_const (2 : ℕ))
  have hfit : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (avg (s n ω) n - θ))
      atTop (fun y : ℝ => σ*y) (fun _ => μ) (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hCLT ?_
      (fun n => (measurable_const.mul ((hm n).sub measurable_const)).aemeasurable)
    convert hR using 1
    funext n ω
    simp only [Pi.sub_apply, t]
    ring
  have hInv : ContinuousAt (fun z : ℝ => (Real.sqrt z)⁻¹) (σ^2) :=
    Real.continuous_sqrt.continuousAt.inv₀ (by rw [Real.sqrt_sq hσ.le]; exact hσ.ne')
  have hse := tendstoInMeasure_continuousAt_const (f := fun z : ℝ => (Real.sqrt z)⁻¹) hV hInv
  simp only [Real.sqrt_sq hσ.le] at hse
  exact studentized_contrast_coverage (fun n ω => avg (s n ω) n)
    (fun n ω => Real.sqrt (variance (s n ω) n)) (fun n => Real.sqrt n) θ hσ.ne' hfit hse
    (fun n => ((Real.continuous_sqrt.measurable.comp (hv' n)).inv).aemeasurable)
    (HasLaw.id (μ := gaussianReal 0 1)) c hc

end
end Econometrics.Estimation.CrossFitted.Split
