module

public import Econometrics.Inference.NoisyTilt
public import Econometrics.Estimation.NoisyLearners
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # Local likelihood for noisy adjustment

The product weights tilt the first n
observations on the baseline space, leaving the remaining rows unused.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory ENNReal
namespace Econometrics.NoisyAdjustment.Tilt
noncomputable section

variable {Ω : Type*} (obs : ℕ → Ω → Obs)

def delta (n : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range n, S (obs i ω)) / Real.sqrt n

def L (t : ℝ) (n : ℕ) (ω : Ω) :=
  Real.exp (t * delta obs n ω - n * Real.log (Z (t / Real.sqrt n)))

def alternative [MeasurableSpace Ω] (μ : Measure Ω) (obs : ℕ → Ω → Obs) (t : ℝ) (n : ℕ) :=
  μ.withDensity (fun ω => ENNReal.ofReal (L obs t n ω))

theorem L_prod (t : ℝ) (n : ℕ) (ω : Ω) :
    L obs t n ω = ∏ i : Fin n, Real.exp (t / Real.sqrt n * S (obs i ω)) /
      Z (t / Real.sqrt n) := by
  simp_rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => S (obs i ω)), L, Real.exp_sub,
    Real.exp_natCast_mul, Real.exp_log (Z_pos _)]
  unfold delta
  ring_nf

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hobs : ∀ i, Measurable (obs i)) (hi : iIndepFun obs μ)
  (hl : ∀ i, HasLaw (obs i) (law hp hm) μ)

include hobs in
theorem measurable_delta (n : ℕ) : Measurable (delta obs n) :=
  (Finset.measurable_fun_sum _ (fun i _ =>
    (measurable_of_finite S).comp (hobs i))).div_const _

include hobs in
theorem measurable_L (t : ℝ) (n : ℕ) : Measurable (L obs t n) := by
  unfold L
  have hd := measurable_delta obs hobs n
  fun_prop

omit [IsProbabilityMeasure μ] in
include hobs hi hl in
theorem integral_L (t : ℝ) (n : ℕ) : (∫ ω, L obs t n ω ∂μ) = 1 := by
  let u := t / Real.sqrt n
  let f (z : Obs) := Real.exp (u * S z) / Z u
  let W (i : Fin n) (ω : Ω) := f (obs i ω)
  have hf := measurable_of_finite f
  have hw : iIndepFun W μ :=
    (hi.precomp (show Function.Injective (fun i : Fin n => i.val) from Fin.val_injective)).comp
      (fun _ => f) (fun _ => hf)
  have hmW (i : Fin n) : AEStronglyMeasurable (W i) μ :=
    (hf.comp (hobs i)).aestronglyMeasurable
  have he (i : Fin n) : (∫ ω, W i ω ∂μ) = 1 := by
    refine ((hl i).integral_comp (f := f) hf.aestronglyMeasurable).trans ?_
    unfold f
    rw [integral_div, mgf_eq, div_self (Z_pos _).ne']
  simp_rw [L_prod]
  change (∫ ω, ∏ i, W i ω ∂μ) = 1
  rw [hw.integral_fun_prod_eq_prod_integral hmW]
  simp [he]

omit [IsProbabilityMeasure μ] in
include hobs hi hl in
theorem alternative_prob (t : ℝ) (n : ℕ) :
    IsProbabilityMeasure (alternative μ obs t n) := by
  have he := integral_L obs hobs hi hl t n
  have hint : Integrable (L obs t n) μ := by
    by_contra h
    exact one_ne_zero (he.symm.trans (integral_undef h))
  constructor
  rw [alternative, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    he, ENNReal.ofReal_one]

include hobs hi hl in
theorem delta_clt :
    TendstoInDistribution (delta obs) atTop id (fun _ => μ) (gaussianReal 0 1) := by
  let Y (i : ℕ) (ω : Ω) := S (obs i ω)
  have hs := measurable_of_finite S
  have hind : iIndepFun Y μ := hi.comp (fun _ => S) (fun _ => hs)
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ :=
    ((hl i).identDistrib (hl 0)).comp hs
  have hmean : (∫ ω, Y 0 ω ∂μ) = 0 :=
    ((hl 0).integral_comp (f := S) hs.aestronglyMeasurable).trans mean_zero
  have hv : Var[Y 0; μ] = 1 := by
    have hY : Measurable (Y 0) := hs.comp (hobs 0)
    rw [variance_eq_integral hY.aemeasurable, hmean]
    simp only [sub_zero]
    exact ((hl 0).integral_comp (f := fun z => S z ^ 2)
      (measurable_of_finite _).aestronglyMeasurable).trans second
  have hlim : HasLaw id (gaussianReal 0 Var[Y 0; μ].toNNReal) (gaussianReal 0 1) := by
    rw [hv, Real.toNNReal_one]
    exact HasLaw.id
  have hlp : MemLp (Y 0) 2 μ := finite_lp obs S 0 (hobs 0)
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hlim hlp hind hid
  simp only [hmean, mul_zero, sub_zero] at h
  convert h using 1
  funext n ω
  exact div_eq_inv_mul _ _

include hobs hi hl in
theorem joint (t : ℝ) :
    TendstoInDistribution (fun n ω => (delta obs n ω / 2, L obs t n ω)) atTop
      (fun y : ℝ => (y / 2, Real.exp (t * y - t^2/2))) (fun _ => μ) (gaussianReal 0 1) := by
  let a (n : ℕ) := (n : ℝ) * Real.log (Z (t / Real.sqrt n))
  have ha : TendstoInMeasure μ (fun n _ => a n) atTop (fun _ => t^2/2) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => log_limit t)
  exact (delta_clt obs hobs hi hl).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun w : ℝ × ℝ => (w.1 / 2, Real.exp (t * w.1 - w.2))) (by fun_prop) ha
    (fun _ => aemeasurable_const)

end
end Econometrics.NoisyAdjustment.Tilt
