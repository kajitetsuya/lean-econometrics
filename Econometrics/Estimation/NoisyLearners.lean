module

public import Econometrics.Causal.NoisyDesign
public import Econometrics.Inference.ExactScoreRecovery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Noisy adjustment with two estimated binary risk curves

Each unknown cell probability is either
one quarter or three quarters. The classifier uses the sign of the training
sum of centered bits within the relevant cell. Odd sample sizes use all rows
for evaluation and omit the unmatched last row from training.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Econometrics.Estimation
open Econometrics.Estimation.ScoreRecovery
open scoped Topology ProbabilityTheory
namespace Econometrics.NoisyAdjustment
noncomputable section

def OnGrid (p : Bool → ℝ) := ∀ x, p x = 1/4 ∨ p x = 3/4

theorem OnGrid.interior {p : Bool → ℝ} (h : OnGrid p) (x : Bool) :
    0 < p x ∧ p x < 1 := by
  rcases h x with hx | hx <;> norm_num [hx]

/-- Grid membership discharges both probability bounds for the observation law. -/
theorem OnGrid.valid {p : Bool → ℝ} (h : OnGrid p) : Valid p :=
  fun x => ⟨(h.interior x).1.le, (h.interior x).2.le⟩

def moment (response x : Bool) (z : Obs) : ℝ :=
  if z.1 = x then
    if response then bit z.2.1 * (bit z.2.2 - 1/2) else bit z.2.1 - 1/2
  else 0

def classify (a : ℝ) : ℝ := if 0 < a then 3/4 else 1/4

def index (b : Bool) (j : ℕ) := 2*j + b.toNat

variable {Ω : Type*}

def fit (obs : ℕ → Ω → Obs) (n : ℕ) (ω : Ω) (b r x : Bool) :=
  classify (locationMean (fun j u => moment r x (obs (index b j) u)) (n/2) ω)

def learned (obs : ℕ → Ω → Obs) (n : ℕ) (ω : Ω) (k : ℕ) :=
  let b := decide (k % 2 = 0)
  score (fit obs n ω b false) (fit obs n ω b true) (obs k ω)

variable {p m : Bool → ℝ} (hp : Valid p) (hm : Valid m)

private theorem moment_mean (r x : Bool) :
    (∫ z, moment r x z ∂law hp hm) =
      (if r then p x else 1) * ((if r then m x else p x) - 1/2) / 2 := by
  rw [expectation]
  cases x <;> cases r <;> simp [cell, target, moment, bit] <;> ring_nf <;> simp

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (obs : ℕ → Ω → Obs) (hobs : ∀ k, Measurable (obs k)) (hi : iIndepFun obs μ)
  (hl : ∀ k, HasLaw (obs k) (law hp hm) μ)

theorem finite_lp (f : Obs → ℝ) (k : ℕ) (hk : Measurable (obs k)) :
    MemLp (fun ω => f (obs k ω)) 2 μ := by
  refine MemLp.of_bound ((measurable_of_finite f).comp hk).aestronglyMeasurable
    (∑ z, ‖f z‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun z => ‖f z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (obs k ω))

include hi hl hobs in
private theorem slln (f : Obs → ℝ) (j : ℕ → ℕ) (hj : Function.Injective j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => locationMean (fun i u => f (obs (j i) u)) n ω)
      atTop (𝓝 (∫ z, f z ∂law hp hm)) := by
  let Y (i : ℕ) (ω : Ω) := f (obs (j i) ω)
  have hf := measurable_of_finite f
  have hind : iIndepFun Y μ := (hi.precomp hj).comp (fun _ => f) (fun _ => hf)
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ :=
    ((hl (j i)).identDistrib (hl (j 0))).comp hf
  have int : Integrable (Y 0) μ := (finite_lp (μ := μ) obs f _ (hobs (j 0))).integrable (by norm_num)
  have he : (∫ ω, Y 0 ω ∂μ) = _ := (hl (j 0)).integral_comp (f := f) hf.aestronglyMeasurable
  simpa only [locationMean, he] using strong_law_ae_real Y int
    (fun _ _ hij => hind.indepFun hij) hid

include hi hl hobs in
theorem recover (gp : OnGrid p) (gm : OnGrid m) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ b r x, fit obs n ω b r x = if r then m x else p x := by
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  simp only [Filter.eventually_all]
  intro b r x
  have hj : Function.Injective (index b) := by intro i j h; unfold index at h; omega
  filter_upwards [slln hp hm obs hobs hi hl (moment r x) _ hj] with ω hw
  rw [moment_mean] at hw
  have ha : 0 < (if r then p x else 1) := by split <;> first | exact (gp.interior x).1 | norm_num
  have hg : (if r then m x else p x) = 1/4 ∨ (if r then m x else p x) = 3/4 := by
    split <;> first | exact gm x | exact gp x
  rcases hg with e | e <;> rw [e] at hw ⊢
  · filter_upwards [(hw.comp ht).eventually (gt_mem_nhds (show
      (if r then p x else 1) * ((1:ℝ)/4 - 1/2) / 2 < 0 by linarith))] with n hn
    exact ite_eq_right (not_lt.mpr (le_of_lt hn))
  · filter_upwards [(hw.comp ht).eventually (lt_mem_nhds (show
      0 < (if r then p x else 1) * ((3:ℝ)/4 - 1/2) / 2 by linarith))] with n hn
    exact ite_eq_left hn

omit [IsProbabilityMeasure μ] in
include hi hobs in
/-- All predictions trained on one parity are independent of the full opposite stream. -/
theorem fold_independent (n : ℕ) (b : Bool) :
    IndepFun (fun ω => fit obs n ω b) (fun ω j => obs (index (!b) j) ω) μ := by
  let S := Set.range (index b)
  let T := Set.range (index (!b))
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases b <;> simp [index] at h <;> omega
  let train (o : S → Obs) (r x : Bool) := classify
    (locationMean (fun j (_ : Unit) => moment r x (o ⟨index b j, j, rfl⟩)) (n/2) ())
  let test (o : T → Obs) (j : ℕ) := o ⟨index (!b) j, j, rfl⟩
  have htrain : Measurable train := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun x => ?_
    unfold train classify locationMean
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt measurable_const ((Finset.measurable_fun_sum _ fun i _ =>
      (measurable_of_finite (moment r x)).comp (measurable_pi_apply _)).div_const _)
  exact (hi.indepFun_set S T hd hobs).comp htrain
    (show Measurable test from Measurable.of_eval fun _ => measurable_pi_apply _)

include hobs in
private theorem meas_fit (n : ℕ) (b r x : Bool) :
    Measurable (fun ω => fit obs n ω b r x) := by
  unfold fit classify locationMean
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt measurable_const ((Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_finite (moment r x)).comp (hobs _)).div_const _)

include hobs in
theorem meas_learned (n k : ℕ) :
    Measurable (fun ω => learned obs n ω k) := by
  have hf (r : Bool) : Measurable (fun ω => fit obs n ω (decide (k%2=0)) r (obs k ω).1) := by
    have hx := (hobs k).fst
    let b := decide (k%2=0)
    have he : (fun ω => fit obs n ω b r (obs k ω).1) = fun ω =>
        if (obs k ω).1 then fit obs n ω b r true else fit obs n ω b r false := by
      funext ω
      cases h : (obs k ω).1 <;> simp
    change Measurable (fun ω => fit obs n ω b r (obs k ω).1)
    rw [he]
    exact Measurable.ite (hx (measurableSet_singleton true))
      (meas_fit obs hobs n b r true) (meas_fit obs hobs n b r false)
  unfold learned score
  have hd := (measurable_of_finite bit).comp (hobs k).snd.fst
  have hy := (measurable_of_finite bit).comp (hobs k).snd.snd
  exact (hf true).add ((hd.div (hf false)).mul (hy.sub (hf true)))

def bad (p m : Bool → ℝ) (obs : ℕ → Ω → Obs) (n : ℕ) : Set Ω :=
  {ω | ¬ ∀ b r x, fit obs n ω b r x = if r then m x else p x}

omit [MeasurableSpace Ω] in
theorem learned_eq (n : ℕ) (ω : Ω) (hw : ω ∉ bad p m obs n) (k : ℕ) :
    learned obs n ω k = score p m (obs k ω) := by
  have h := not_not.mp hw
  simp [learned, score, h]

include hi hl hobs in
theorem bad_tendsto (gp : OnGrid p) (gm : OnGrid m) :
    Tendsto (fun n => μ (bad p m obs n)) atTop (𝓝 0) := by
  let F (n : ℕ) := (bad p m obs n).indicator (fun _ => (1:ℝ))
  have hf (n : ℕ) : Measurable (F n) := by
    apply measurable_const.indicator
    change MeasurableSet ({ω | ∀ b r x, fit obs n ω b r x = if r then m x else p x}ᶜ)
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun r => MeasurableSet.iInter fun x =>
      measurableSet_eq_fun (meas_fit obs hobs n b r x) measurable_const
  have h : TendstoInMeasure μ F atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable)
    filter_upwards [recover hp hm obs hobs hi hl gp gm] with ω hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    exact (Set.indicator_of_notMem (show ω ∉ bad p m obs n from not_not.mpr hn) _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp h 1 zero_lt_one) (fun _ => bot_le) ?_
  intro n
  exact measure_mono fun ω hw => by
    change 1 ≤ dist (F n ω) 0
    simp [F, hw]

def estimate (obs : ℕ → Ω → Obs) (n : ℕ) :=
  locationMean (fun k ω => learned obs n ω k) n

def fittedVariance (obs : ℕ → Ω → Obs) (n : ℕ) :=
  locationFittedScoreVariance (fun k ω => learned obs n ω k) n

include hi hl hobs in
/-- The normalized error equals the sum of influences eventually almost surely. -/
theorem linearization (gp : OnGrid p) (gm : OnGrid m) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, Real.sqrt n * (estimate obs n ω - target m) =
      (∑ k ∈ Finset.range n, influence p m (obs k ω)) / Real.sqrt n := by
  filter_upwards [recover hp hm obs hobs hi hl gp gm] with ω hw
  filter_upwards [hw, eventually_gt_atTop 0] with n hn hn'
  have he := learned_eq obs n ω (show ω ∉ bad p m obs n from not_not.mpr hn)
  have hnr : 0 < (n : ℝ) := by positivity
  simp only [estimate, locationMean, he, influence, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  simp [Real.sq_sqrt hnr.le]

private theorem score_mean :
    (∫ z, score p m z ∂law hp hm) = target m := by
  rw [expectation]
  simp [cell, target, score, bit]
  ring

include hi hl hobs in
theorem variance_consistency (gp : OnGrid p) (gm : OnGrid m) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fittedVariance obs n ω) atTop
      (𝓝 (∫ z, influence p m z ^ 2 ∂law hp hm)) := by
  filter_upwards [recover hp hm obs hobs hi hl gp gm,
    slln hp hm obs hobs hi hl (score p m) id Function.injective_id,
    slln hp hm obs hobs hi hl (fun z => influence p m z ^ 2) id Function.injective_id]
    with ω hw hmean hsq
  rw [score_mean] at hmean
  have ht := hsq.sub ((hmean.sub_const (target m)).pow 2)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at ht
  apply ht.congr'
  filter_upwards [hw, eventually_gt_atTop 0] with n hn hn'
  have he := learned_eq obs n ω (show ω ∉ bad p m obs n from not_not.mpr hn)
  let Y (i : ℕ) := score p m (obs i ω)
  have hex (a : ℝ) : (∑ i ∈ Finset.range n, (Y i - a)^2) =
      (∑ i ∈ Finset.range n, Y i ^ 2) - 2 * a * (∑ i ∈ Finset.range n, Y i) +
        (n : ℝ) * a^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [fittedVariance, locationFittedScoreVariance, locationMean, he, id_eq, influence]
  change (∑ i ∈ Finset.range n, (Y i - target m)^2) / (n : ℝ) -
    ((∑ i ∈ Finset.range n, Y i) / (n : ℝ) - target m)^2 =
    (∑ i ∈ Finset.range n, (Y i - (∑ j ∈ Finset.range n, Y j) / (n : ℝ))^2) / (n : ℝ)
  rw [hex, hex]
  field_simp
  ring

include hi hl hobs in
/-- Feasible pointwise coverage under the separated two-point cell model. -/
theorem coverage (gp : OnGrid p) (gm : OnGrid m) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | target m ∈ scoreConfidenceSet (learned obs) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let Y (k : ℕ) (ω : Ω) := score p m (obs k ω)
  have hs := measurable_of_finite (score p m)
  have hY (k : ℕ) : Measurable (Y k) := hs.comp (hobs k)
  have hmean : (∫ ω, Y 0 ω ∂μ) = target m :=
    ((hl 0).integral_comp (f := score p m) hs.aestronglyMeasurable).trans (score_mean hp hm)
  have hv : 0 < Var[Y 0; μ] := by
    rw [variance_eq_integral (hY 0).aemeasurable, hmean]
    have hf := measurable_of_finite (fun z => influence p m z ^ 2)
    have he := ((hl 0).integral_comp (f := fun z => influence p m z ^ 2)
      hf.aestronglyMeasurable)
    change 0 < ∫ ω, influence p m (obs 0 ω) ^ 2 ∂μ
    exact lt_of_lt_of_eq (variance_pos hp hm (fun x => (gp.interior x).1) gm.interior) he.symm
  exact scoreConfidenceSet_coverage (learned obs) Y (meas_learned obs hobs) hY
    (hi.comp (fun _ => score p m) (fun _ => hs))
    (fun k => ((hl k).identDistrib (hl 0)).comp hs)
    (finite_lp obs _ _ (hobs 0)) _ hmean _ (Real.sqrt_pos.mpr hv)
    (Real.sq_sqrt hv.le).symm _ (bad_tendsto hp hm obs hobs hi hl gp gm)
    (fun n ω hw k _ => learned_eq obs n ω hw k) c hc

end
end Econometrics.NoisyAdjustment
