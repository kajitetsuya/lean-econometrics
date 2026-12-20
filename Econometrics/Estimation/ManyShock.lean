module

public import Econometrics.Estimation.ShiftShareIV
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.FunProp
public import Mathlib.Probability.CondVar
import Mathlib.Tactic.Ring

/-! # Many-shock dispersion and probability limits -/

@[expose] public section
set_option maxHeartbeats 1000000

open MeasureTheory Filter
open scoped BigOperators ProbabilityTheory Topology ENNReal Matrix

namespace Econometrics.Estimation.ShiftShareIV

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J : Type*} [Fintype J]

/-- The random coefficients are the exposure masses times the shock-level residuals, and
are measurable in the conditioning information. -/
def residualScore (a g : J → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j, a j ω * g j ω

omit [IsProbabilityMeasure μ] in
/-- Conditional lack of correlation eliminates all the off-diagonal terms. The products
whose integrability is needed for pulling out the conditional coefficients are precisely
the two-score products, which follow from square integrability of the weighted shocks. -/
theorem condExp_residualScore_sq (m : MeasurableSpace Ω)
    (a g : J → Ω → ℝ) (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hg : ∀ j, MemLp (g j) 2 μ) (hw : ∀ j, MemLp (a j * g j) 2 μ)
    (hcross : ∀ j k, j ≠ k → μ[g j * g k | m] =ᵐ[μ] 0) :
    μ[(fun ω => residualScore a g ω ^ 2) | m] =ᵐ[μ]
      fun ω => ∑ j, a j ω ^ 2 * μ[(fun ω => g j ω ^ 2) | m] ω := by
  classical
  let W (j k : J) : Ω → ℝ := fun ω => (a j ω * g j ω) * (a k ω * g k ω)
  have hW (j k : J) : Integrable (W j k) μ := (hw j).integrable_mul (hw k)
  have hProd (j k : J) : W j k = (a j * a k) * (g j * g k) := by
    ext ω
    simp only [W, Pi.mul_apply]
    ring
  have hPull (j k : J) : μ[W j k | m] =ᵐ[μ] (a j * a k) * μ[g j * g k | m] := by
    rw [hProd]
    exact condExp_mul_of_stronglyMeasurable_left (ha j |>.mul (ha k))
      (hProd j k ▸ hW j k) ((hg j).integrable_mul (hg k))
  have hSum (j : J) : μ[(∑ k, W j k) | m] =ᵐ[μ]
      fun ω => a j ω ^ 2 * μ[(fun ω => g j ω ^ 2) | m] ω := by
    refine (condExp_finsetSum (s := Finset.univ) (fun k _ => hW j k) m).trans ?_
    filter_upwards [Filter.eventually_all.mpr (hPull j),
      Filter.eventually_all.mpr (fun k => show ∀ᵐ ω ∂μ, j ≠ k → μ[g j * g k | m] ω = 0 by
        by_cases h : j = k
        · exact Eventually.of_forall fun _ hn => (hn h).elim
        · exact (hcross j k h).mono fun _ hz _ => hz)] with ω hp hc
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [hp k, Pi.mul_apply, hc k (Ne.symm hk), mul_zero])
      (fun h => (h (Finset.mem_univ j)).elim), hp j]
    simp only [Pi.mul_apply, pow_two]
    rfl
  have hEq : (fun ω => residualScore a g ω ^ 2) = ∑ j, ∑ k, W j k := by
    ext ω
    simp only [residualScore, W, pow_two, Finset.sum_mul_sum, Finset.sum_apply]
  rw [hEq]
  refine (condExp_finsetSum (s := Finset.univ)
    (fun j _ => integrable_finsetSum' _ fun k _ => hW j k) m).trans ?_
  filter_upwards [Filter.eventually_all.mpr hSum] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hω j

omit [IsProbabilityMeasure μ] in
/-- Conditional centering and the same pre-shock information also center the residual score. -/
theorem condExp_residualScore (m : MeasurableSpace Ω)
    (a g : J → Ω → ℝ) (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hg : ∀ j, Integrable (g j) μ) (hw : ∀ j, Integrable (a j * g j) μ)
    (hzero : ∀ j, μ[g j | m] =ᵐ[μ] 0) :
    μ[residualScore a g | m] =ᵐ[μ] 0 := by
  classical
  have hEq : residualScore a g = ∑ j, a j * g j := by
    ext ω
    simp only [residualScore, Finset.sum_apply, Pi.mul_apply]
  rw [hEq]
  refine (condExp_finsetSum (s := Finset.univ) (fun j _ => hw j) m).trans ?_
  have hh (j : J) : μ[a j * g j | m] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left (ha j) (hw j) (hg j)).trans ?_
    filter_upwards [hzero j] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
    rw [hω, mul_zero]
  filter_upwards [Filter.eventually_all.mpr hh] with ω hω
  simp only [Finset.sum_apply, hω, Pi.zero_apply, Finset.sum_const_zero]

/-- For conditionally centered shocks, the score's conditional variance is the sum of
the shock conditional variances weighted by squared exposure-residual coefficients. -/
theorem condVar_residualScore (m : MeasurableSpace Ω)
    (a g : J → Ω → ℝ) (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hg : ∀ j, MemLp (g j) 2 μ) (hw : ∀ j, MemLp (a j * g j) 2 μ)
    (hzero : ∀ j, μ[g j | m] =ᵐ[μ] 0)
    (hcross : ∀ j k, j ≠ k → μ[g j * g k | m] =ᵐ[μ] 0) :
    Var[residualScore a g; μ | m] =ᵐ[μ]
      fun ω => ∑ j, a j ω ^ 2 * Var[g j; μ | m] ω := by
  have hi (j : J) : Integrable (g j) μ := (hg j).integrable (by norm_num)
  have hwi (j : J) : Integrable (a j * g j) μ := (hw j).integrable (by norm_num)
  have hZ := @condExp_residualScore Ω mΩ μ J _ m a g ha hi hwi hzero
  have hdiag (j : J) : μ[(fun ω => g j ω ^ 2) | m] =ᵐ[μ] Var[g j; μ | m] := by
    unfold ProbabilityTheory.condVar
    refine condExp_congr_ae ?_
    filter_upwards [hzero j] with ω hω
    simp [hω]
  unfold ProbabilityTheory.condVar
  refine (condExp_congr_ae ?_).trans
    ((@condExp_residualScore_sq Ω mΩ μ J _ m a g ha hg hw hcross).trans ?_)
  · filter_upwards [hZ] with ω hω
    simp [hω]
  · filter_upwards [Filter.eventually_all.mpr hdiag] with ω hω
    exact Finset.sum_congr rfl fun j _ => by
      change a j ω ^ 2 * μ[(fun ω => g j ω ^ 2) | m] ω = a j ω ^ 2 * Var[g j; μ | m] ω
      rw [hω j]

/-- A uniform bound on the conditional shock variances times the expected dispersion of the
weighted residuals bounds the unconditional squared score. -/
theorem integral_residualScore_sq_le (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (a g : J → Ω → ℝ) (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hg : ∀ j, MemLp (g j) 2 μ) (hw : ∀ j, MemLp (a j * g j) 2 μ)
    (hcross : ∀ j k, j ≠ k → μ[g j * g k | m] =ᵐ[μ] 0)
    (haLp : ∀ j, MemLp (a j) 2 μ) (C : ℝ)
    (hbound : ∀ j, ∀ᵐ ω ∂μ, μ[(fun ω => g j ω ^ 2) | m] ω ≤ C) :
    (∫ ω, residualScore a g ω ^ 2 ∂μ) ≤ C * ∫ ω, ∑ j, a j ω ^ 2 ∂μ := by
  have hR := @condExp_residualScore_sq Ω mΩ μ J _ m a g ha hg hw hcross
  rw [← integral_condExp hm, integral_congr_ae hR, ← integral_const_mul]
  refine integral_mono_ae (integrable_condExp.congr hR)
    ((integrable_finsetSum _ fun j _ => (haLp j).integrable_sq).const_mul C) ?_
  filter_upwards [Filter.eventually_all.mpr hbound] with ω hω
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hω j) (sq_nonneg _)

/-- An arbitrary finite shock set per row and a uniform conditional variance bound suffice
when the expected squared coefficients vanish. -/
theorem residualScore_tendstoInMeasure {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ n, m n ≤ mΩ)
    (a g : (n : ℕ) → J n → Ω → ℝ)
    (ha : ∀ n j, StronglyMeasurable[m n] (a n j))
    (hg : ∀ n j, MemLp (g n j) 2 μ) (hw : ∀ n j, MemLp (a n j * g n j) 2 μ)
    (hcross : ∀ n j k, j ≠ k → μ[g n j * g n k | m n] =ᵐ[μ] 0)
    (haLp : ∀ n j, MemLp (a n j) 2 μ) (C : ℝ)
    (hbound : ∀ n j, ∀ᵐ ω ∂μ, μ[(fun ω => g n j ω ^ 2) | m n] ω ≤ C)
    (hdisp : Tendsto (fun n => ∫ ω, ∑ j, a n j ω ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n => residualScore (a n) (g n)) atTop (fun _ => 0) := by
  apply Econometrics.Statistics.tendstoInMeasure_of_integral_square
  · intro n
    exact (memLp_finsetSum _ fun j _ => hw n j).integrable_sq
  · have hlim := hdisp.const_mul C
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => integral_residualScore_sq_le (m n) (hm n) (a n) (g n)
        (ha n) (hg n) (hw n) (hcross n) (haLp n) C (hbound n))

omit [IsProbabilityMeasure μ] in
/-- The score-to-coefficient transfer allows a first stage that converges in probability
to a nonzero constant. The coefficient is the usual totalized Lean quotient on rows with
an exactly zero sample first stage. -/
theorem coefficient_tendstoInMeasure {S R : ℕ → Ω → ℝ} {r β : ℝ}
    (hS : TendstoInMeasure μ S atTop (fun _ => 0))
    (hR : TendstoInMeasure μ R atTop (fun _ => r)) (hr : r ≠ 0) :
    TendstoInMeasure μ (fun n ω => (β * R n ω + S n ω) / R n ω) atTop (fun _ => β) := by
  let ratio (p : ℝ × ℝ) : ℝ := (β * p.2 + p.1) / p.2
  have hnum : Continuous (fun p : ℝ × ℝ => β * p.2 + p.1) := by fun_prop
  have hden : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (0, r) := continuous_snd.continuousAt
  have hc : ContinuousAt ratio (0, r) :=
    hnum.continuousAt.div hden hr
  have hβ : ratio (0, r) = β := by dsimp [ratio]; rw [add_zero, mul_div_cancel_right₀ _ hr]
  have hpair : TendstoInMeasure μ (fun n ω => (S n ω, R n ω)) atTop (fun _ => (0, r)) :=
    Econometrics.Statistics.tendstoInMeasure_prod_const hS hR
  have hp : TendstoInMeasure μ (fun n ω => ratio (S n ω, R n ω)) atTop (fun _ => ratio (0, r)) :=
    Econometrics.Statistics.tendstoInMeasure_continuousAt_const (f := ratio) hpair hc
  rw [hβ] at hp
  exact hp

/-- The residual half of BHJ's conditional second-moment assumption turns expected
exposure dispersion into expected dispersion of the weighted residuals. The smaller
sigma algebra here contains the exposure information. -/
theorem weightedResidual_dispersion_le (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (s e : J → Ω → ℝ) (hs : ∀ j, StronglyMeasurable[m] (s j))
    (hsLp : ∀ j, MemLp (s j) 2 μ) (he : ∀ j, MemLp (e j) 2 μ)
    (hse : ∀ j, MemLp (s j * e j) 2 μ) (M : ℝ)
    (hM : ∀ j, ∀ᵐ ω ∂μ, μ[(fun ω => e j ω ^ 2) | m] ω ≤ M) :
    (∫ ω, ∑ j, (s j ω * e j ω) ^ 2 ∂μ) ≤ M * ∫ ω, ∑ j, s j ω ^ 2 ∂μ := by
  have h (j : J) : (∫ ω, (s j ω * e j ω) ^ 2 ∂μ) ≤ M * ∫ ω, s j ω ^ 2 ∂μ := by
    let f (ω : Ω) := s j ω ^ 2
    let g (ω : Ω) := e j ω ^ 2
    have hEq : (fun ω => (s j ω * e j ω) ^ 2) = f * g := by
      ext ω
      simp [f, g, mul_pow]
    have hfg : Integrable (f * g) μ := hEq ▸ (hse j).integrable_sq
    have hPull : μ[f * g | m] =ᵐ[μ] f * μ[g | m] :=
      condExp_mul_of_stronglyMeasurable_left ((hs j).pow 2) hfg (he j).integrable_sq
    rw [hEq, ← integral_condExp hm (f := f * g), integral_congr_ae hPull, ← integral_const_mul]
    refine integral_mono_ae (integrable_condExp.congr hPull) ((hsLp j).integrable_sq.const_mul M) ?_
    filter_upwards [hM j] with ω hω
    change f ω * μ[g | m] ω ≤ M * f ω
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hω (sq_nonneg _)
  have hI (j : J) : Integrable (fun ω => (s j ω * e j ω) ^ 2) μ := (hse j).integrable_sq
  have hW (j : J) : Integrable (fun ω => s j ω ^ 2) μ := (hsLp j).integrable_sq
  rw [integral_finsetSum _ (fun j _ => hI j),
    integral_finsetSum _ (fun j _ => hW j), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j

namespace Design

variable {I : Type*} [Fintype I]

omit mΩ in
/-- Exposure times the aggregated residual is the coefficient of a shock in the unit-level
residual moment, including shocks with zero exposure. -/
theorem unitMoment_eq_residualScore (d : Design I J) (g : J → Ω → ℝ) (e : I → ℝ) (ω : Ω) :
    d.unitMoment (fun j => g j ω) e =
      residualScore (fun j _ => d.shockMass j * d.shockAverage e j) g ω := by
  rw [d.unitMoment_eq_shockMoment]
  unfold shockMoment residualScore
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem unitMoment_scale_add (d : Design I J) (g : J → ℝ) (x e : I → ℝ) (β : ℝ) :
    d.unitMoment g (fun i => β * x i + e i) =
      β * d.unitMoment g x + d.unitMoment g e := by
  unfold unitMoment
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- With complete shares, subtracting a common shock mean leaves the unit moment
unchanged against a weighted-mean-zero variable. -/
theorem unitMoment_shift {I : Type*} [Fintype I] (d : Design I J)
    (g : J → ℝ) (c : ℝ) (x : I → ℝ) (hx : (∑ i, d.weight i * x i) = 0) :
    d.unitMoment (fun j => g j - c) x = d.unitMoment g x := by
  have hinstr (i : I) : d.instrument (fun j => g j - c) i = d.instrument g i - c := by
    unfold instrument
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, d.share_sum, one_mul]
  unfold unitMoment
  simp_rw [hinstr, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have heq : (∑ i, d.weight i * c * x i) = c * ∑ i, d.weight i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [heq, hx, mul_zero, sub_zero]

/-- Intercept controls make the IV coefficient invariant to subtracting a common shock mean.
The resulting ratio uses the mean-adjusted shocks against the weighted residuals. -/
theorem unitIV_eq_centeredShockRatio {K : Type*} [Fintype K] [DecidableEq K]
    [DecidableEq I] (d : Design I J) (C : Matrix I K ℝ)
    (hC : Function.Injective (d.weightedControls C).mulVec)
    (hIntercept : ∃ b : K → ℝ, C *ᵥ b = fun _ => 1) (g : J → ℝ) (c : ℝ) (x y : I → ℝ) :
    d.unitIV C g x y =
      d.unitMoment (fun j => g j - c) (d.residual C y) /
      d.unitMoment (fun j => g j - c) (d.residual C x) := by
  unfold unitIV
  rw [d.residualized_instrument_moment C hC g y, d.residualized_instrument_moment C hC g x,
    d.unitMoment_shift g c _ (d.weighted_mean_residual_eq_zero C hC hIntercept y),
    d.unitMoment_shift g c _ (d.weighted_mean_residual_eq_zero C hC hIntercept x)]

end Design

/-- Unit-level IV consistency. The design and raw-scale residual are fixed by the conditioning
information. Residualization may have already been applied to the regressor and outcome. -/
theorem unitMomentIV_tendstoInMeasure
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (d : (n : ℕ) → Ω → Design (I n) (J n))
    (g : (n : ℕ) → J n → Ω → ℝ) (x y e : (n : ℕ) → Ω → I n → ℝ)
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ n, m n ≤ mΩ) {r β : ℝ} (hr : r ≠ 0)
    (hModel : ∀ n ω i, y n ω i = β * x n ω i + e n ω i)
    (hFirst : TendstoInMeasure μ (fun n ω => (d n ω).unitMoment (fun j => g n j ω) (x n ω))
      atTop (fun _ => r))
    (hg : ∀ n j, MemLp (g n j) 2 μ)
    (hcross : ∀ n j k, j ≠ k → μ[g n j * g n k | m n] =ᵐ[μ] 0)
    (C : ℝ) (hbound : ∀ n j, ∀ᵐ ω ∂μ, μ[(fun ω => g n j ω ^ 2) | m n] ω ≤ C)
    (a : (n : ℕ) → J n → Ω → ℝ)
    (hA : ∀ n j ω, a n j ω = (d n ω).shockMass j * (d n ω).shockAverage (e n ω) j)
    (ha : ∀ n j, StronglyMeasurable[m n] (a n j))
    (hw : ∀ n j, MemLp (a n j * g n j) 2 μ) (haLp : ∀ n j, MemLp (a n j) 2 μ)
    (hdisp : Tendsto (fun n => ∫ ω, ∑ j, a n j ω ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => (d n ω).unitMoment (fun j => g n j ω) (y n ω) /
      (d n ω).unitMoment (fun j => g n j ω) (x n ω)) atTop (fun _ => β) := by
  have hScore := residualScore_tendstoInMeasure m hm a g ha hg hw hcross haLp C hbound hdisp
  have hEq (n : ℕ) (ω : Ω) : (d n ω).unitMoment (fun j => g n j ω) (y n ω) =
      β * (d n ω).unitMoment (fun j => g n j ω) (x n ω) + residualScore (a n) (g n) ω := by
    rw [show y n ω = fun i => β * x n ω i + e n ω i from funext (hModel n ω),
      (d n ω).unitMoment_scale_add]
    congr 1
    rw [(d n ω).unitMoment_eq_shockMoment]
    unfold Design.shockMoment residualScore
    exact Finset.sum_congr rfl fun j _ => by rw [hA]; ring
  simp_rw [hEq]
  exact coefficient_tendstoInMeasure hScore hFirst hr

end Econometrics.Estimation.ShiftShareIV












