module

public import Econometrics.Statistics.Sampling.CovarianceRange
public import Econometrics.Statistics.Sampling.MartingaleArray
public import Econometrics.Statistics.Sampling.StochasticOrder
public import Econometrics.Statistics.Testing.NormalInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded martingale differences and feasible inference

The observed score has a common conditional mean. Its centered increment
is bounded and its average predictable second moment converges in probability.
The conditional variance may vary across time and histories.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory NNReal
noncomputable section
namespace Econometrics.Statistics.BoundedMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {K : ℝ}

/-- A bounded martingale difference, recorded one step after the conditioning history. -/
structure Difference (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (K : ℝ) : Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ (k+1)] (X k)
  centered : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0
  bounded : ∀ k, ∀ᵐ ω ∂μ, |X k ω| ≤ K

def average (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω

def predictable (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (k : ℕ) : Ω → ℝ := μ[(fun ω => X k ω ^ 2) | ℱ k]

namespace Difference

variable (h : Difference μ ℱ X K)
include h

theorem memLp (k : ℕ) : MemLp (X k) 2 μ :=
  (memLp_const K).mono' ((h.adapted k).mono (ℱ.le _)).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using h.bounded k)

theorem mean_zero (k : ℕ) : (∫ ω, X k ω ∂μ) = 0 := by
  rw [← integral_condExp (ℱ.le k) (f := X k), integral_congr_ae (h.centered k)]
  simp

theorem orthogonal {i j : ℕ} (hij : i < j) : cov[X i, X j; μ] = 0 := by
  rw [covariance_eq_sub (h.memLp i) (h.memLp j), h.mean_zero, zero_mul, sub_zero]
  have hp := condExp_mul_of_stronglyMeasurable_left
    ((h.adapted i).mono (ℱ.mono (Nat.succ_le_of_lt hij)))
    ((h.memLp i).integrable_mul (h.memLp j)) ((h.memLp j).integrable (by norm_num))
  rw [← integral_condExp (ℱ.le j) (f := X i * X j), integral_congr_ae hp]
  have he : (X i * μ[X j | ℱ j]) =ᵐ[μ] 0 := by
    filter_upwards [h.centered j] with ω hw
    simp [hw]
  rw [integral_congr_ae he]
  simp

theorem average_zero : TendstoInMeasure μ (average X) atTop (fun _ => 0) := by
  refine covarianceRange_lln X 0 0 (((K - -K)/2)^2) h.memLp h.mean_zero ?_
    (fun _ _ hij => h.orthogonal hij)
  exact fun i => variance_le_sq_of_bounded
    (by filter_upwards [h.bounded i] with ω hb; exact abs_le.mp hb)
    (h.memLp i).aemeasurable

/-- The squared score minus its predictable mean is a bounded difference. -/
theorem square_difference :
    Difference μ ℱ (fun k ω => X k ω ^ 2 - predictable μ ℱ X k ω) (K^2) := by
  constructor
  · intro k
    have hp : StronglyMeasurable[ℱ k] (predictable μ ℱ X k) := stronglyMeasurable_condExp
    exact ((h.adapted k).measurable.pow_const 2).stronglyMeasurable.sub (hp.mono (ℱ.mono (Nat.le_succ k)))
  · intro k
    let Y := fun ω => X k ω ^ 2
    change μ[Y - μ[Y | ℱ k] | ℱ k] =ᵐ[μ] 0
    refine (condExp_sub (h.memLp k).integrable_sq integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp,
      sub_self]
  · intro k
    have hl : (0 : Ω → ℝ) ≤ᵐ[μ] predictable μ ℱ X k :=
      condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    have hb : (fun ω => X k ω ^ 2) ≤ᵐ[μ] fun _ => K^2 := by
      filter_upwards [h.bounded k] with ω hw
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hu := condExp_mono (m := ℱ k) (h.memLp k).integrable_sq (integrable_const _) hb
    rw [condExp_const (ℱ.le k)] at hu
    filter_upwards [hl, hb, hu] with ω h₀ h₁ h₂
    change 0 ≤ predictable μ ℱ X k ω at h₀
    change predictable μ ℱ X k ω ≤ K^2 at h₂
    exact abs_le.mpr ⟨by linarith [sq_nonneg (X k ω)], by linarith⟩

/-- The bracket need only stabilize on average. -/
theorem square_consistent {v : ℝ}
    (hq : TendstoInMeasure μ (average (predictable μ ℱ X)) atTop (fun _ => v)) :
    TendstoInMeasure μ (average (fun k ω => X k ω ^ 2)) atTop (fun _ => v) := by
  have hs := tendstoInMeasure_continuousAt_const (f := fun p : ℝ × ℝ => p.1 + p.2)
    (tendstoInMeasure_prod_const (E := ℝ) (F := ℝ) h.square_difference.average_zero hq)
    (continuous_fst.add continuous_snd).continuousAt
  simp only [average, Finset.sum_sub_distrib, mul_sub, sub_add_cancel, zero_add] at hs
  exact hs

end Difference

namespace Difference

variable (h : Difference μ ℱ X K)

def row (n : ℕ) : MartingaleArray.Row μ n where
  filtration := ℱ
  increment k := (Real.sqrt n)⁻¹ • X k
  adapted k := (h.adapted k).const_smul _
  squareIntegrable k := (h.memLp k).const_smul _
  centered k := by
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [h.centered k] with ω hw
    simp [hw]

theorem variance_row (n k : ℕ) :
    (h.row n).variance k =ᵐ[μ] (n : ℝ)⁻¹ • predictable μ ℱ X k := by
  have he : (fun ω => (h.row n).increment k ω ^ 2) =
      (n : ℝ)⁻¹ • (fun ω => X k ω ^ 2) := by
    ext ω
    simp only [row, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [MartingaleArray.Row.variance, he]
  exact condExp_smul _ _ _

/-- After square-root scaling, bounded innovations eventually have no tail above
any fixed positive threshold. -/
theorem stabilizes {v : ℝ≥0}
    (hq : TendstoInMeasure μ (average (predictable μ ℱ X)) atTop (fun _ => (v : ℝ))) :
    MartingaleArray.Stabilizes h.row v := by
  constructor
  · refine hq.congr' (.of_forall fun n => ?_) EventuallyEq.rfl
    filter_upwards [ae_all_iff.mpr (h.variance_row n)] with ω hw
    simp only [average, MartingaleArray.Row.bracket, hw, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  · intro ε hε
    have hdec : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * K) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const K
    have hz : ∀ᶠ n in atTop, (h.row n).lindeberg ε =ᵐ[μ] 0 := by
      filter_upwards [hdec.eventually_lt_const hε] with n hn
      have ht (k : ℕ) : (h.row n).tail ε k =ᵐ[μ] 0 := by
        have he : (fun ω => if ε < |(h.row n).increment k ω|
            then (h.row n).increment k ω ^ 2 else 0) =ᵐ[μ] 0 := by
          filter_upwards [h.bounded k] with ω hw
          have hb : |(h.row n).increment k ω| ≤ (Real.sqrt n)⁻¹ * K := by
            change |(Real.sqrt n)⁻¹ * X k ω| ≤ _
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)]
            exact mul_le_mul_of_nonneg_left hw (by positivity)
          simp [not_lt_of_ge ((hb.trans_lt hn).le)]
        unfold MartingaleArray.Row.tail
        exact (condExp_congr_ae he).trans (by rw [condExp_zero])
      filter_upwards [ae_all_iff.mpr ht] with ω hw
      simp [MartingaleArray.Row.lindeberg, hw]
    exact TendstoInMeasure.congr' (hz.mono fun _ h => h.symm) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds))

include h in
/-- Terminal CLT allowing a degenerate limit. -/
theorem clt {v : ℝ≥0}
    (hq : TendstoInMeasure μ (average (predictable μ ℱ X)) atTop (fun _ => (v : ℝ))) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * average X n ω)
      atTop (fun z : ℝ => Real.sqrt v * z) (fun _ => μ) (gaussianReal 0 1) := by
  have he : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v :=
    Subtype.ext (Real.sq_sqrt v.coe_nonneg)
  have hg := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt (v : ℝ))
  rw [mul_zero, mul_one, he] at hg
  refine (MartingaleArray.terminal_tendstoInDistribution _ (h.stabilizes hq)
    _ hg).congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  simp only [average, MartingaleArray.Row.partialSum, row, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, ← mul_assoc]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ))).ne'
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]

end Difference

/-- Centered observations. The mean θ is used for analysis alone. -/
def centered (Y : ℕ → Ω → ℝ) (θ : ℝ) (k : ℕ) (ω : Ω) := Y k ω - θ

/-- Observable empirical second central moment. -/
def varianceEstimate (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  average (fun k ω => Y k ω ^ 2) n ω - (average Y n ω) ^ 2

/-- Pointwise interval with the convention on degenerate samples. -/
def interval (Y : ℕ → Ω → ℝ) (n : ℕ) (α : ℝ) (ω : Ω) :=
  normalContrastInterval (average Y n ω) (varianceEstimate Y n ω) (Real.sqrt n) α

theorem average_centered (Y : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    average (centered Y θ) n ω = average Y n ω - θ := by
  simp only [average, centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]

theorem varianceEstimate_centered (Y : ℕ → Ω → ℝ) (θ : ℝ) :
    varianceEstimate (centered Y θ) = varianceEstimate Y := by
  funext n ω
  by_cases hn : n = 0
  · simp [hn, varianceEstimate, average]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [varianceEstimate, varianceEstimate, average_centered _ _ n hn]
  simp only [average, centered, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp
  ring

theorem varianceEstimate_consistent {Y : ℕ → Ω → ℝ} {θ v : ℝ}
    (h : Difference μ ℱ (centered Y θ) K)
    (hq : TendstoInMeasure μ (average (predictable μ ℱ (centered Y θ))) atTop (fun _ => v)) :
    TendstoInMeasure μ (varianceEstimate Y) atTop (fun _ => v) := by
  have hs := tendstoInMeasure_continuousAt_const (f := fun p : ℝ × ℝ => p.1 - p.2^2)
    (tendstoInMeasure_prod_const (E := ℝ) (F := ℝ) (h.square_consistent hq) h.average_zero)
    (continuous_fst.sub (continuous_snd.pow 2)).continuousAt
  rw [← varianceEstimate_centered Y θ]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hs
  exact hs

theorem varianceEstimate_measurable (Y : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable (varianceEstimate Y n) := by
  unfold varianceEstimate average
  fun_prop

theorem measurable_membership (Y : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    (n : ℕ) (α t : ℝ) : MeasurableSet {ω | t ∈ interval Y n α ω} := by
  have ha : Measurable (average Y n) := by unfold average; fun_prop
  exact measurableSet_mem_normalContrastInterval ha (varianceEstimate_measurable Y hm n)
    (Real.sqrt n) α t

/-- Only the first n scores enter either endpoint of the interval. -/
theorem interval_prefix {Y Z : ℕ → Ω → ℝ} {n : ℕ} {ω ω' : Ω}
    (h : ∀ k < n, Y k ω = Z k ω') (α : ℝ) : interval Y n α ω = interval Z n α ω' := by
  have he : average Y n ω = average Z n ω' :=
    congrArg (fun z : ℝ => (n : ℝ)⁻¹ * z) (Finset.sum_congr rfl fun k hk => h k (Finset.mem_range.mp hk))
  have hs : average (fun k ω => Y k ω ^ 2) n ω = average (fun k ω => Z k ω ^ 2) n ω' :=
    congrArg (fun z : ℝ => (n : ℝ)⁻¹ * z)
      (Finset.sum_congr rfl fun k hk => congrArg (fun x : ℝ => x^2) (h k (Finset.mem_range.mp hk)))
  rw [interval, interval, varianceEstimate, varianceEstimate, he, hs]

/-- Pointwise limiting coverage. Positive limiting variance is needed for calibration. -/
theorem coverage {Y : ℕ → Ω → ℝ} {θ : ℝ} {v : ℝ≥0} (h : Difference μ ℱ (centered Y θ) K)
    (hq : TendstoInMeasure μ (average (predictable μ ℱ (centered Y θ))) atTop (fun _ => (v : ℝ)))
    (hv : 0 < (v : ℝ)) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun n => μ.real {ω | θ ∈ interval Y n α ω}) atTop (𝓝 (1 - α)) := by
  have hm (k : ℕ) : Measurable (Y k) := by
    have hy := ((h.adapted k).mono (ℱ.le _)).measurable.add_const θ
    simpa only [centered, sub_add_cancel] using hy
  have ht : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (average Y n ω - θ))
      atTop (fun z : ℝ => Real.sqrt v * z) (fun _ => μ) (gaussianReal 0 1) := by
    refine (h.clt hq).congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    by_cases hn : n = 0
    · simp [hn]
    rw [average_centered _ _ _ hn]
  exact normalContrastInterval_coverage (average Y) (varianceEstimate Y) (fun n => Real.sqrt n)
    θ hα hα' (Real.sqrt_pos.mpr hv)
    ((eventually_gt_atTop 0).mono fun _ hn => Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    ht (by rw [Real.sq_sqrt hv.le]; exact varianceEstimate_consistent h hq)
    (varianceEstimate_measurable Y hm) HasLaw.id

end Econometrics.Statistics.BoundedMartingale
