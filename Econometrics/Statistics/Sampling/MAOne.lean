module

public import Econometrics.Statistics.Sampling.MovingAverage
public import Econometrics.Statistics.Sampling.StochasticOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A moving average with unequal coefficients

Observation i is θ + ε(i+1) + b ε(i). The terminal CLT allows a zero
coefficient sum. This distinction matters when studentizing the mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Statistics.MAOne

variable {Ω : Type*} (θ b : ℝ) (ε : ℕ → Ω → ℝ)

/-- The observations use adjacent innovations, including ε₀ at the left boundary. -/
def process (i : ℕ) (ω : Ω) : ℝ := θ + (ε (i+1) ω + b * ε i ω)

theorem endpoint (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, (process θ b ε i ω - θ)) =
      (1+b) * ∑ i ∈ Finset.range n, ε i ω + (ε n ω - ε 0 ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; unfold process; ring

private theorem normalized (n : ℕ) (ω : Ω) :
    Real.sqrt n * (scoreSampleMean (process θ b ε) n ω - θ) =
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        ((1+b) * ε i ω + (-ε i ω) - (-ε (i+1) ω)) := by
  have h (i : ℕ) : (1+b) * ε i ω + (-ε i ω) - (-ε (i+1) ω) =
      process θ b ε i ω - θ := by unfold process; ring
  simp_rw [h]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr := Real.sqrt_pos.mpr hp
  rw [scoreSampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hp.le]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Square-integrable centered innovations. The fourth moment
is required only for the subsequent lag-product estimates. -/
structure Innovations (ε : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ i, Measurable (ε i)
  independent : iIndepFun ε μ
  identical : ∀ i, IdentDistrib (ε i) (ε 0) μ μ
  square : MemLp (ε 0) 2 μ
  centered : (∫ ω, ε 0 ω ∂μ) = 0

variable {ε}

omit [IsProbabilityMeasure μ] in
theorem process_measurable (h : Innovations ε μ) (i : ℕ) : Measurable (process θ b ε i) :=
  measurable_const.add ((h.measurable _).add (measurable_const.mul (h.measurable _)))

theorem process_memLp (h : Innovations ε μ) (i : ℕ) : MemLp (process θ b ε i) 2 μ := by
  have hl (k : ℕ) := (h.identical k).memLp_iff.mpr h.square
  exact (memLp_const θ).add ((hl (i+1)).add ((hl i).const_smul b))

theorem process_mean (h : Innovations ε μ) (i : ℕ) :
    (∫ ω, process θ b ε i ω ∂μ) = θ := by
  have hi (k : ℕ) := ((h.identical k).memLp_iff.mpr h.square).integrable one_le_two
  have hsum : Integrable (fun ω => ε (i+1) ω + b * ε i ω) μ :=
    (hi (i+1)).add ((hi i).const_mul b)
  simp only [process]
  rw [integral_add (integrable_const θ) hsum,
    integral_add (hi (i+1)) ((hi i).const_mul b), integral_const_mul,
    (h.identical (i+1)).integral_eq, (h.identical i).integral_eq, h.centered]
  simp

theorem gamma_zero (h : Innovations ε μ) (i : ℕ) :
    cov[process θ b ε i, process θ b ε i; μ] = (1 + b^2) * Var[ε 0; μ] := by
  have hl (k : ℕ) := (h.identical k).memLp_iff.mpr h.square
  have hs := (hl (i+1)).add ((hl i).const_smul b)
  rw [covariance_self (process_measurable θ b h i).aemeasurable]
  change Var[fun ω => θ + (ε (i+1) + b • ε i) ω; μ] = _
  rw [variance_const_add hs.aestronglyMeasurable,
    variance_add (hl (i+1)) ((hl i).const_smul b), covariance_smul_right,
    (h.independent.indepFun (by omega : i+1 ≠ i)).covariance_eq_zero (hl _) (hl _),
    variance_smul, (h.identical (i+1)).variance_eq, (h.identical i).variance_eq]
  ring

theorem gamma_one (h : Innovations ε μ) (i : ℕ) :
    cov[process θ b ε i, process θ b ε (i+1); μ] = b * Var[ε 0; μ] := by
  have hl (k : ℕ) := (h.identical k).memLp_iff.mpr h.square
  have hs (k : ℕ) := (hl (k+1)).add ((hl k).const_smul b)
  have hz {j k : ℕ} (hne : j ≠ k) : cov[ε j, ε k; μ] = 0 :=
    (h.independent.indepFun hne).covariance_eq_zero (hl j) (hl k)
  change cov[fun ω => θ + (ε (i+1) + b • ε i) ω,
    fun ω => θ + (ε (i+1+1) + b • ε (i+1)) ω; μ] = b * Var[ε 0; μ]
  rw [covariance_const_add_left ((hs i).integrable one_le_two),
    covariance_const_add_right ((hs (i+1)).integrable one_le_two),
    covariance_add_left (hl (i+1)) ((hl i).const_smul b) (hs (i+1)),
    covariance_smul_left,
    covariance_add_right (hl _) (hl _) ((hl _).const_smul b),
    covariance_add_right (hl _) (hl _) ((hl _).const_smul b),
    covariance_smul_right, covariance_smul_right,
    hz (j := i+1) (k := i+1+1) (by omega), hz (j := i) (k := i+1+1) (by omega),
    hz (j := i) (k := i+1) (by omega),
    covariance_self (h.measurable (i+1)).aemeasurable, (h.identical (i+1)).variance_eq]
  ring

omit [IsProbabilityMeasure μ] in
theorem endpoint_negligible (h : Innovations ε μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (-ε 0 ω - -ε n ω))
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_coboundary_of_uniform_eLpNorm (fun k => -ε k)
    _ h.square.neg.eLpNorm_ne_top
  intro n
  simp [eLpNorm_neg, (h.identical n).eLpNorm_eq]

theorem signed_mean_clt (h : Innovations ε μ) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[ε 0; μ].toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (scoreSampleMean (process θ b ε) n ω - θ)) atTop (fun z => (1+b)*Z z)
      (fun _ => μ) ν := by
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, ε k ω)
      atTop Z (fun _ => μ) ν := by
    simpa only [h.centered, mul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_mul_sum_sub hZ h.square h.independent h.identical
  let D (k : ℕ) (ω : Ω) := (1+b) * ε k ω
  have hd : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, D k ω)
      atTop (fun z => (1+b)*Z z) (fun _ => μ) ν := by
    simpa only [D, ← Finset.mul_sum, mul_left_comm (Real.sqrt _)⁻¹ (1+b),
      Function.comp_def] using hclt.continuous_comp
        (show Continuous (fun t : ℝ => (1+b)*t) from continuous_const.mul continuous_id)
  simp_rw [normalized]
  exact tendstoInDistribution_coboundary D (fun k => -ε k) _ hd
    (endpoint_negligible h) (fun n => (((h.measurable 0).neg.sub (h.measurable n).neg).const_mul _).aemeasurable)

/-- Long-run variance of the mean on the square-root scale. -/
def lrv (b v : ℝ) := (1+b)^2 * v

theorem lrv_eq (h : Innovations ε μ) (i : ℕ) :
    lrv b Var[ε 0; μ] = cov[process θ b ε i, process θ b ε i; μ] +
      2 * cov[process θ b ε i, process θ b ε (i+1); μ] := by
  rw [gamma_zero θ b h, gamma_one θ b h, lrv]
  ring

omit [IsProbabilityMeasure μ] in
theorem lrv_pos (hb : 1+b ≠ 0) (hv : 0 < Var[ε 0; μ]) :
    0 < lrv b Var[ε 0; μ] := mul_pos (sq_pos_of_ne_zero hb) hv

theorem mean_lln (h : Innovations ε μ) :
    TendstoInMeasure μ (scoreSampleMean (process θ b ε)) atTop (fun _ => θ) :=
  tendstoInMeasure_of_bounded_scaled_error (r := fun n => Real.sqrt n)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (boundedAlong_of_tendstoInDistribution (signed_mean_clt θ b h (HasLaw.id (μ := gaussianReal 0 Var[ε 0; μ].toNNReal))))

/-- The normalized mean has the nonnegative square-root scale for either sign
of the total coefficient. -/
theorem mean_clt (h : Innovations ε μ) (hb : 1+b ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (scoreSampleMean (process θ b ε) n ω - θ)) atTop
      (fun z : ℝ => Real.sqrt (lrv b Var[ε 0; μ]) * z) (fun _ => μ) (gaussianReal 0 1) := by
  let v := Var[ε 0; μ]
  have hv : 0 ≤ v := variance_nonneg _ _
  let c := Real.sqrt (lrv b v) / (1+b)
  have hc : c^2 = v := by
    unfold c
    rw [div_pow, Real.sq_sqrt (show 0 ≤ lrv b v from mul_nonneg (sq_nonneg _) hv), lrv,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]
  have hv' : NNReal.mk (c^2) (sq_nonneg _) = v.toNNReal :=
    Subtype.ext (hc.trans (Real.coe_toNNReal v hv).symm)
  have hz := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c
  rw [mul_zero, mul_one, hv'] at hz
  have he : (1+b)*c = Real.sqrt (lrv b v) := mul_div_cancel₀ _ hb
  simpa only [id_eq, ← mul_assoc, he] using signed_mean_clt θ b h hz

end Econometrics.Statistics.MAOne
