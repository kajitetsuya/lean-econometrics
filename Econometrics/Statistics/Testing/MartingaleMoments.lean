module

public import Econometrics.Statistics.Testing.BoundedMartingale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Feasible terminal inference under a uniform fourth-moment bound

The predictable variance may depend on the history. A uniform unconditional
fourth-moment bound controls both the conditional Lindeberg sum and the error
in replacing the predictable bracket with the empirical variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory NNReal
noncomputable section
namespace Econometrics.Statistics.MartingaleMoments
open BoundedMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {K : ℝ}

/-- Uniform fourth moments. Integrability is explicit because Lean's real
integral convention assigns zero to a nonintegrable function. -/
structure Difference (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (K : ℝ) : Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ (k+1)] (X k)
  centered : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0
  integrable : ∀ k, Integrable (fun ω => X k ω ^ 4) μ
  fourth : ∀ k, (∫ ω, X k ω ^ 4 ∂μ) ≤ K

private theorem proj_bound {f : Ω → ℝ} {s : MeasurableSpace Ω}
    (hs : s ≤ m) (hf : MemLp f 2 μ) :
    Var[f - μ[f | s]; μ] ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let q := μ[f | s]
  have hq : MemLp q 2 μ := hf.condExp (by norm_num)
  have hzero : μ[f - q | s] =ᵐ[μ] 0 := by
    refine (condExp_sub (hf.integrable (by norm_num)) integrable_condExp s).trans ?_
    rw [condExp_of_stronglyMeasurable hs stronglyMeasurable_condExp integrable_condExp, sub_self]
  have hcross : (∫ ω, q ω * (f ω - q ω) ∂μ) = 0 := by
    have hh : StronglyMeasurable[s] q := stronglyMeasurable_condExp
    have he := condExp_mul_of_stronglyMeasurable_left hh
      (hq.integrable_mul (hf.sub hq)) ((hf.sub hq).integrable (by norm_num))
    change (∫ ω, (q * (f - q)) ω ∂μ) = 0
    rw [← integral_condExp hs, integral_congr_ae he]
    have h' : (q * μ[f - q | s]) =ᵐ[μ] 0 := by
      filter_upwards [hzero] with ω hw
      simp [hw]
    rw [integral_congr_ae h']
    simp
  have hidentity : (∫ ω, f ω ^ 2 ∂μ) =
      (∫ ω, (f ω - q ω)^2 ∂μ) + ∫ ω, q ω ^ 2 ∂μ := by
    have hI : Integrable (fun ω => q ω * (f ω - q ω)) μ := hq.integrable_mul (hf.sub hq)
    have he (ω : Ω) : f ω ^ 2 =
        (f ω - q ω)^2 + q ω ^ 2 + 2 * (q ω * (f ω - q ω)) := by ring
    simp_rw [he]
    have hr : Integrable (fun ω => (f ω - q ω)^2) μ := (hf.sub hq).integrable_sq
    have ha : Integrable (fun ω => (f ω - q ω)^2 + q ω^2) μ := hr.add hq.integrable_sq
    rw [integral_add ha (hI.const_mul 2),
      integral_add hr hq.integrable_sq, integral_const_mul, hcross,
      mul_zero, add_zero]
  refine (variance_le_expectation_sq (hf.sub hq).aestronglyMeasurable).trans ?_
  rw [hidentity]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- An almost-sure envelope supplies a uniform fourth-moment bound. -/
theorem of_bounded (h : BoundedMartingale.Difference μ ℱ X K) : Difference μ ℱ X (K^4) := by
  have hb (k : ℕ) : ∀ᵐ ω ∂μ, X k ω ^ 4 ≤ K^4 := by
    filter_upwards [h.bounded k] with ω hw
    simpa only [show 4 = 2 * 2 by decide, pow_mul, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) hw 4
  have hi (k : ℕ) : Integrable (fun ω => X k ω ^ 4) μ := by
    refine (integrable_const (K^4)).mono'
      ((((h.adapted k).mono (ℱ.le _)).measurable.pow_const 4).aestronglyMeasurable) ?_
    filter_upwards [hb k] with ω hw
    change ‖X k ω ^ 4‖ ≤ K^4
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ X k ω ^ 4)]
    exact hw
  refine ⟨h.adapted, h.centered, hi, ?_⟩
  intro k
  simpa using integral_mono_ae (hi k) (integrable_const (K^4)) (hb k)

namespace Difference
variable (h : Difference μ ℱ X K)
include h

omit [IsProbabilityMeasure μ] in
private theorem lpSq (k : ℕ) : MemLp (fun ω => X k ω ^ 2) 2 μ := by
  have hm := ((h.adapted k).mono (ℱ.le _)).measurable
  apply (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2
  simpa only [← pow_mul] using h.integrable k

theorem memLp (k : ℕ) : MemLp (X k) 2 μ :=
  (memLp_two_iff_integrable_sq ((h.adapted k).mono (ℱ.le _)).aestronglyMeasurable).2
    ((h.lpSq k).integrable (by norm_num))

/-- The observed second moment tracks the average predictable variance. -/
theorem square_error :
    TendstoInMeasure μ (BoundedMartingale.average
      (fun k ω => X k ω ^ 2 - predictable μ ℱ X k ω)) atTop (fun _ => 0) := by
  let R (k : ℕ) (ω : Ω) := X k ω ^ 2 - predictable μ ℱ X k ω
  have ha (k : ℕ) : StronglyMeasurable[ℱ (k+1)] (R k) := by
    have hp : StronglyMeasurable[ℱ k] (predictable μ ℱ X k) := stronglyMeasurable_condExp
    exact ((h.adapted k).measurable.pow_const 2).stronglyMeasurable.sub (hp.mono (ℱ.mono k.le_succ))
  have hi (k : ℕ) : MemLp (R k) 2 μ := (h.lpSq k).sub ((h.lpSq k).condExp (m := ℱ k) (by norm_num))
  have hz (k : ℕ) : μ[R k | ℱ k] =ᵐ[μ] 0 := by
    let Y := fun ω => X k ω ^ 2
    change μ[Y - μ[Y | ℱ k] | ℱ k] =ᵐ[μ] 0
    refine (condExp_sub (h.memLp k).integrable_sq integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp,
      sub_self]
  have hm (k : ℕ) : (∫ ω, R k ω ∂μ) = 0 := by
    rw [← integral_condExp (ℱ.le k), integral_congr_ae (hz k)]
    simp
  refine covarianceRange_lln R 0 0 K hi hm ?_ ?_
  · intro k
    apply (proj_bound (ℱ.le k) (h.lpSq k)).trans
    simpa only [← pow_mul] using h.fourth k
  · intro i j hij
    rw [covariance_eq_sub (hi i) (hi j), hm, zero_mul, sub_zero]
    have hp := condExp_mul_of_stronglyMeasurable_left
      ((ha i).mono (ℱ.mono (Nat.succ_le_of_lt hij)))
      ((hi i).integrable_mul (hi j)) ((hi j).integrable (by norm_num))
    rw [← integral_condExp (ℱ.le j) (f := R i * R j), integral_congr_ae hp]
    have he : (R i * μ[R j | ℱ j]) =ᵐ[μ] 0 := by
      filter_upwards [hz j] with ω hw
      simp [hw]
    rw [integral_congr_ae he]
    simp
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
/-- Expected conditional Lindeberg sum, with the explicit fourth moment rate. -/
theorem expected_tail (n : ℕ) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    (∫ ω, (h.row n).lindeberg ε ω ∂μ) ≤ (K / ε^2) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hb (k : ℕ) : (∫ ω, (h.row n).tail ε k ω ∂μ) ≤ ((n:ℝ)⁻¹)^2 * K / ε^2 := by
    let T := fun ω => if ε < |(h.row n).increment k ω| then (h.row n).increment k ω ^ 2 else 0
    change (∫ ω, μ[T | ℱ k] ω ∂μ) ≤ _
    rw [integral_condExp (ℱ.le k)]
    have hnT : (0 : Ω → ℝ) ≤ᵐ[μ] T := by
      refine Eventually.of_forall fun ω => ?_
      change 0 ≤ T ω
      unfold T
      split <;> positivity
    have hM : T ≤ᵐ[μ] (fun ω => ((n:ℝ)⁻¹)^2 * X k ω ^ 4 / ε^2) := by
      refine Eventually.of_forall fun ω => ?_
      unfold T
      split
      · rename_i hx
        have hsq := pow_le_pow_left₀ he.le hx.le 2
        rw [sq_abs] at hsq
        have hid : (h.row n).increment k ω ^ 2 = (n:ℝ)⁻¹ * X k ω ^ 2 := by
          simp only [row, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]
        apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
        exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by rw [hid]; ring)
      · positivity
    apply (integral_mono_of_nonneg hnT (((h.integrable k).const_mul _).div_const _) hM).trans
    rw [integral_div, integral_const_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.fourth k) (sq_nonneg _))
      (sq_nonneg _)
  unfold MartingaleArray.Row.lindeberg
  rw [integral_finsetSum _ (fun k _ => show Integrable ((h.row n).tail ε k) μ from integrable_condExp)]
  apply (Finset.sum_le_sum (s := Finset.range n) (fun k _ => hb k)).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp

/-- Markov's inequality turns the expected tail bound into conditional Lindeberg. -/
theorem lindeberg {ε : ℝ} (he : 0 < ε) :
    TendstoInMeasure μ (fun n => (h.row n).lindeberg ε) atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun δ hd => ?_
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (K/ε^2)).div_const δ
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let L := (h.row n).lindeberg ε
  have hi : Integrable L μ := integrable_finsetSum _ fun _ _ => integrable_condExp
  have hp : ∀ᵐ ω ∂μ, 0 ≤ L ω := by
    filter_upwards [ae_all_iff.mpr ((h.row n).tail_nonneg ε)] with ω hw
    exact Finset.sum_nonneg fun k _ => hw k
  have hM := mul_meas_ge_le_integral_of_nonneg (f := fun ω => ‖L ω‖)
    (Eventually.of_forall fun ω => norm_nonneg _) hi.norm δ
  have heq : (fun ω => ‖L ω‖) =ᵐ[μ] L := hp.mono fun _ hx => Real.norm_of_nonneg hx
  rw [integral_congr_ae heq] at hM
  simp only [sub_zero]
  exact (le_div_iff₀' hd).mpr (hM.trans (h.expected_tail n hn he))

theorem stabilizes {v : ℝ≥0}
    (hq : TendstoInMeasure μ (BoundedMartingale.average (predictable μ ℱ X)) atTop
      (fun _ => (v : ℝ))) :
    MartingaleArray.Stabilizes h.row v := by
  refine ⟨hq.congr' (.of_forall fun n => ?_) EventuallyEq.rfl, fun _ he => h.lindeberg he⟩
  filter_upwards [ae_all_iff.mpr (h.variance_row n)] with ω hw
  simp only [BoundedMartingale.average, MartingaleArray.Row.bracket, hw, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
/-- Terminal CLT allowing a degenerate limit. -/
theorem clt {v : ℝ≥0}
    (hq : TendstoInMeasure μ (BoundedMartingale.average (predictable μ ℱ X)) atTop (fun _ => (v : ℝ))) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * BoundedMartingale.average X n ω)
      atTop (fun z : ℝ => Real.sqrt v * z) (fun _ => μ) (gaussianReal 0 1) := by
  have he : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v :=
    Subtype.ext (Real.sq_sqrt v.coe_nonneg)
  have hg := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt (v : ℝ))
  rw [mul_zero, mul_one, he] at hg
  refine (MartingaleArray.terminal_tendstoInDistribution _ (h.stabilizes hq)
    _ hg).congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  simp only [BoundedMartingale.average, MartingaleArray.Row.partialSum, row, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, ← mul_assoc]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ))).ne'
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]

theorem average_zero {v : ℝ≥0}
    (hq : TendstoInMeasure μ (BoundedMartingale.average (predictable μ ℱ X)) atTop
      (fun _ => (v : ℝ))) :
    TendstoInMeasure μ (BoundedMartingale.average X) atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_bounded_scaled_error
    (r := fun n => Real.sqrt n) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) ?_
  simpa only [sub_zero, smul_eq_mul] using boundedAlong_of_tendstoInDistribution (h.clt hq)

theorem square_consistent {v : ℝ}
    (hq : TendstoInMeasure μ (BoundedMartingale.average (predictable μ ℱ X)) atTop (fun _ => v)) :
    TendstoInMeasure μ (BoundedMartingale.average (fun k ω => X k ω ^ 2)) atTop (fun _ => v) := by
  have hs := tendstoInMeasure_continuousAt_const (f := fun p : ℝ × ℝ => p.1 + p.2)
    (tendstoInMeasure_prod_const (E := ℝ) (F := ℝ) h.square_error hq)
    (continuous_fst.add continuous_snd).continuousAt
  simp only [BoundedMartingale.average, Finset.sum_sub_distrib, mul_sub, sub_add_cancel, zero_add] at hs
  exact hs

end Difference

theorem varianceEstimate_consistent {Y : ℕ → Ω → ℝ} {θ : ℝ} {v : ℝ≥0}
    (h : Difference μ ℱ (centered Y θ) K)
    (hq : TendstoInMeasure μ (BoundedMartingale.average (predictable μ ℱ (centered Y θ)))
      atTop (fun _ => (v : ℝ))) :
    TendstoInMeasure μ (varianceEstimate Y) atTop (fun _ => (v : ℝ)) := by
  have hs := tendstoInMeasure_continuousAt_const (f := fun p : ℝ × ℝ => p.1 - p.2^2)
    (tendstoInMeasure_prod_const (E := ℝ) (F := ℝ) (h.square_consistent hq) (h.average_zero hq))
    (continuous_fst.sub (continuous_snd.pow 2)).continuousAt
  rw [← varianceEstimate_centered Y θ]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hs
  exact hs

/-- Pointwise limiting coverage. Positive limiting variance is needed for calibration. -/
theorem coverage {Y : ℕ → Ω → ℝ} {θ : ℝ} {v : ℝ≥0} (h : Difference μ ℱ (centered Y θ) K)
    (hq : TendstoInMeasure μ (BoundedMartingale.average (predictable μ ℱ (centered Y θ))) atTop (fun _ => (v : ℝ)))
    (hv : 0 < (v : ℝ)) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun n => μ.real {ω | θ ∈ interval Y n α ω}) atTop (𝓝 (1 - α)) := by
  have hm (k : ℕ) : Measurable (Y k) := by
    have hy := ((h.adapted k).mono (ℱ.le _)).measurable.add_const θ
    simpa only [centered, sub_add_cancel] using hy
  have ht : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (BoundedMartingale.average Y n ω - θ))
      atTop (fun z : ℝ => Real.sqrt v * z) (fun _ => μ) (gaussianReal 0 1) := by
    refine (h.clt hq).congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    by_cases hn : n = 0
    · simp [hn]
    rw [average_centered _ _ _ hn]
  exact normalContrastInterval_coverage (BoundedMartingale.average Y) (varianceEstimate Y) (fun n => Real.sqrt n)
    θ hα hα' (Real.sqrt_pos.mpr hv)
    ((eventually_gt_atTop 0).mono fun _ hn => Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    ht (by rw [Real.sq_sqrt hv.le]; exact varianceEstimate_consistent h hq)
    (varianceEstimate_measurable Y hm) HasLaw.id
end Econometrics.Statistics.MartingaleMoments
