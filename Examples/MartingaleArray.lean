module

import Econometrics.Statistics.Sampling.MartingaleArray
import Econometrics.Statistics.Sampling.MovingAverage
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

/-! # A serially dependent martingale difference with predictable scale -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory NNReal ENNReal

namespace Econometrics.Statistics.MartingaleArray.Examples

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The next sign is multiplied by a function of the previous sign. -/
def score (s : ℕ → Ω → ℝ) (a : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (1 + a * s k ω) * s (k + 1) ω

private theorem sign_abs (x : ℝ) (hx : x ^ 2 = 1) : |x| = 1 := by
  have h := sq_abs x
  rw [hx] at h
  nlinarith [abs_nonneg x]

omit mΩ in
private theorem score_bound (s : ℕ → Ω → ℝ) (a : ℝ)
    (hsq : ∀ j ω, s j ω ^ 2 = 1) (k : ℕ) (ω : Ω) :
    |score s a k ω| ≤ 1 + |a| := by
  unfold score
  rw [abs_mul, sign_abs _ (hsq _ _), mul_one]
  exact (abs_add_le _ _).trans (by rw [abs_one, abs_mul, sign_abs _ (hsq _ _), mul_one])

private theorem rowLp (s : ℕ → Ω → ℝ) (hs : ∀ k, StronglyMeasurable (s k))
    (a : ℝ) (hsq : ∀ j ω, s j ω ^ 2 = 1) (n k : ℕ) :
    MemLp (fun ω => (Real.sqrt n)⁻¹ * score s a k ω) 2 μ := by
  refine (memLp_const ((Real.sqrt n)⁻¹ * (1 + |a|))).mono' ?_ ?_
  · have hm (i : ℕ) := (hs i).measurable
    unfold score
    fun_prop
  · exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (score_bound s a hsq k ω) (by positivity)

noncomputable def row (s : ℕ → Ω → ℝ) (hs : ∀ k, StronglyMeasurable (s k))
    (hi : iIndepFun s μ) (hzero : ∀ k, (∫ ω, s k ω ∂μ) = 0)
    (hsq : ∀ j ω, s j ω ^ 2 = 1) (a : ℝ) (n : ℕ) : Row μ n where
  filtration := Filtration.natural s hs
  increment k ω := (Real.sqrt n)⁻¹ * score s a k ω
  adapted k := by
    have h0 := ((Filtration.stronglyAdapted_natural hs) k).mono
      ((Filtration.natural s hs).mono (Nat.le_succ k))
    have h1 := (Filtration.stronglyAdapted_natural hs) (k + 1)
    exact stronglyMeasurable_const.mul ((stronglyMeasurable_const.add
      (stronglyMeasurable_const.mul h0)).mul h1)
  squareIntegrable k := rowLp s hs a hsq n k
  centered k := by
    let G (ω : Ω) := (Real.sqrt n)⁻¹ * (1 + a * s k ω)
    have hG : StronglyMeasurable[Filtration.natural s hs k] G := stronglyMeasurable_const.mul
      (stronglyMeasurable_const.add (stronglyMeasurable_const.mul ((Filtration.stronglyAdapted_natural hs) k)))
    have hI : Integrable (G * s (k + 1)) μ := by
      have hEq : G * s (k + 1) = fun ω => (Real.sqrt n)⁻¹ * score s a k ω := by
        ext ω
        simp only [Pi.mul_apply, G, score]
        ring
      rw [hEq]
      exact (rowLp (μ := μ) s hs a hsq n k).integrable (by norm_num)
    have hL (i : ℕ) : MemLp (s i) 2 μ :=
      (memLp_two_iff_integrable_sq (hs i).aestronglyMeasurable).2 (by simp [hsq])
    have hCE : μ[s (k + 1) | Filtration.natural s hs k] =ᵐ[μ] 0 := by
      exact (hi.condExp_natural_ae_eq_of_lt hs (Nat.lt_succ_self k)).trans (Eventually.of_forall fun _ => hzero _)
    have heq : (fun ω => (Real.sqrt n)⁻¹ * score s a k ω) = G * s (k + 1) := by
      ext ω
      dsimp [G, score]
      ring
    rw [heq]
    refine (condExp_mul_of_stronglyMeasurable_left hG hI
      ((hL (k + 1)).integrable (by norm_num))).trans ?_
    filter_upwards [hCE] with ω hω
    simp [hω]

theorem row_variance (s : ℕ → Ω → ℝ) (hs : ∀ k, StronglyMeasurable (s k))
    (hi : iIndepFun s μ) (hzero : ∀ k, (∫ ω, s k ω ∂μ) = 0)
    (hsq : ∀ j ω, s j ω ^ 2 = 1) (a : ℝ) (n k : ℕ) :
    (row s hs hi hzero hsq a n).variance k =ᵐ[μ]
      fun ω => (1 + a ^ 2 + 2 * a * s k ω) / n := by
  let G (ω : Ω) := ((Real.sqrt n)⁻¹ * (1 + a * s k ω)) ^ 2
  have hG : StronglyMeasurable[Filtration.natural s hs k] G :=
    (stronglyMeasurable_const.mul (stronglyMeasurable_const.add
      (stronglyMeasurable_const.mul ((Filtration.stronglyAdapted_natural hs) k)))).pow 2
  have hEq : (fun ω => (row s hs hi hzero hsq a n).increment k ω ^ 2) = G := by
    ext ω
    simp only [row, score, G, mul_pow, hsq, mul_one]
  unfold Row.variance
  rw [hEq]
  have hInt : Integrable G μ := hEq ▸ ((row s hs hi hzero hsq a n).squareIntegrable k).integrable_sq
  change μ[G | Filtration.natural s hs k] =ᵐ[μ] _
  rw [condExp_of_stronglyMeasurable ((Filtration.natural s hs).le k) hG hInt]
  exact Eventually.of_forall fun ω => by
    change G ω = (1 + a ^ 2 + 2 * a * s k ω) / (n : ℝ)
    unfold G
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]
    have hh : (1 + a * s k ω) ^ 2 = 1 + a ^ 2 + 2 * a * s k ω := by
      calc
        _ = 1 + a ^ 2 * s k ω ^ 2 + 2 * a * s k ω := by ring
        _ = _ := by rw [hsq, mul_one]
    rw [hh]

/-- A lagged score is correlated with the next squared score when its predictable scale
depends on the preceding sign. This verifies dependence within the score sequence. -/
theorem adjacent_square_covariance (s : ℕ → Ω → ℝ) (hs : ∀ k, StronglyMeasurable (s k))
    (hi : iIndepFun s μ) (hzero : ∀ k, (∫ ω, s k ω ∂μ) = 0)
    (hsq : ∀ j ω, s j ω ^ 2 = 1) (a : ℝ) (k : ℕ) :
    cov[score s a k, (fun ω => score s a (k + 1) ω ^ 2); μ] = 2 * a := by
  let R := row s hs hi hzero hsq a 1
  let D := score s a k
  let Y (ω : Ω) := score s a (k + 1) ω ^ 2
  have hScore (j : ℕ) : R.increment j = score s a j := by
    ext ω
    simp [R, row]
  have hD : MemLp D 2 μ := by
    simpa only [D, hScore] using R.squareIntegrable k
  have hDmeas : StronglyMeasurable[R.filtration (k + 1)] D := by
    simpa only [D, hScore] using R.adapted k
  have hY : MemLp Y 2 μ := by
    have hMeas : StronglyMeasurable Y := by
      unfold Y
      have ha := R.adapted (k + 1)
      rw [hScore (k + 1)] at ha
      exact (ha.mono (R.filtration.le (k + 2))).pow 2
    refine (memLp_const ((1 + |a|) ^ 2)).mono' hMeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      change ‖score s a (k + 1) ω ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (score_bound s a hsq _ _) 2
  have hD0 : (∫ ω, D ω ∂μ) = 0 := by
    have hz := R.centered k
    rw [hScore k] at hz
    rw [← integral_condExp (R.filtration.le k) (f := D)]
    exact (integral_congr_ae hz).trans (integral_zero _ _)
  let V (ω : Ω) := 1 + a ^ 2 + 2 * a * s (k + 1) ω
  have hCE : μ[Y | R.filtration (k + 1)] =ᵐ[μ] V := by
    have h := row_variance s hs hi hzero hsq a 1 (k + 1)
    change R.variance (k + 1) =ᵐ[μ] _ at h
    unfold Row.variance at h
    rw [hScore (k + 1)] at h
    simpa only [Nat.cast_one, div_one] using h
  have hDY : Integrable (D * Y) μ := hD.integrable_mul hY
  have hPull := condExp_mul_of_stronglyMeasurable_left hDmeas hDY (hY.integrable (by norm_num))
  have hProd : μ[D * Y | R.filtration (k + 1)] =ᵐ[μ] D * V := by
    refine hPull.trans ?_
    filter_upwards [hCE] with ω hω
    simp only [Pi.mul_apply, hω]
  have hExpand : D * V = (fun ω => (1 + a ^ 2) * D ω) + (fun ω => 2 * a * (1 + a * s k ω)) := by
    ext ω
    unfold V D score
    simp only [Pi.mul_apply, Pi.add_apply]
    calc
      _ = (1 + a ^ 2) * ((1 + a * s k ω) * s (k + 1) ω) +
        2 * a * (1 + a * s k ω) * s (k + 1) ω ^ 2 := by ring
      _ = _ := by rw [hsq, mul_one]
  have hS (j : ℕ) : MemLp (s j) 2 μ :=
    (memLp_two_iff_integrable_sq (hs j).aestronglyMeasurable).2 (by simp [hsq])
  have hS1 : Integrable (fun ω => 1 + a * s k ω) μ :=
    (integrable_const _).add (((hS k).integrable (by norm_num)).const_mul a)
  change cov[D, Y; μ] = _
  rw [covariance_eq_sub hD hY, hD0, zero_mul, sub_zero,
    ← integral_condExp (R.filtration.le (k + 1)) (f := D * Y), integral_congr_ae hProd, hExpand,
    integral_add' (((hD.integrable (by norm_num)).const_mul _)) (hS1.const_mul _)]
  simp only [integral_const_mul, hD0, mul_zero, zero_add]
  rw [integral_add (integrable_const _) ((hS k).integrable (by norm_num) |>.const_mul _),
    integral_const_mul, hzero]
  simp

private theorem rows_stabilize (s : ℕ → Ω → ℝ) (hs : ∀ k, StronglyMeasurable (s k))
    (hi : iIndepFun s μ) (hident : ∀ k, IdentDistrib (s k) (s 0) μ μ)
    (hzero : ∀ k, (∫ ω, s k ω ∂μ) = 0) (hsq : ∀ j ω, s j ω ^ 2 = 1) (a : ℝ) :
    Stabilizes (row s hs hi hzero hsq a) (1 + a ^ 2).toNNReal := by
  let R := row s hs hi hzero hsq a
  have hS (j : ℕ) : MemLp (s j) 2 μ :=
    (memLp_two_iff_integrable_sq (hs j).aestronglyMeasurable).2 (by simp [hsq])
  constructor
  · apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (((R n).variance_stronglyMeasurable j).mono ((R n).filtration.le j)).aestronglyMeasurable
    · have hlln := strong_law_ae_real s ((hS 0).integrable (by norm_num))
        (fun _ _ h => hi.indepFun h) hident
      filter_upwards [hlln, ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun k : ℕ =>
        row_variance s hs hi hzero hsq a n k))] with ω hω hV
      rw [hzero] at hω
      have hh := (hω.const_mul (2 * a)).const_add (1 + a^2)
      rw [mul_zero, add_zero] at hh
      have hT : Tendsto (fun (n : ℕ) => (R n).bracket n ω) atTop (𝓝 (1 + a ^ 2)) := by
        refine hh.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        change (1 + a ^ 2) + (2 * a) * ((∑ k ∈ Finset.range n, s k ω) / n) =
          ∑ k ∈ Finset.range n, (R n).variance k ω
        have hvn (k : ℕ) : (R n).variance k ω = (1 + a ^ 2 + 2 * a * s k ω) / n := hV n k
        simp_rw [hvn, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      simpa [Real.toNNReal_of_nonneg (by positivity : 0 ≤ 1 + a ^ 2)] using hT
  · intro ε hε
    have hsqrt : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * (1 + |a|)) atTop (𝓝 0) := by
      have hh := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (1 + |a|)
      simpa using hh
    have hevent : ∀ᶠ n in atTop, ((R n).lindeberg ε) =ᵐ[μ] 0 := by
      filter_upwards [hsqrt.eventually_lt_const hε] with n hn
      have hzero' (k : ℕ) : (R n).tail ε k = 0 := by
        have heq : (fun ω => if ε < |(R n).increment k ω|
            then (R n).increment k ω ^ 2 else 0) = 0 := by
          ext ω
          have hd : |(R n).increment k ω| ≤ (Real.sqrt n)⁻¹ * (1 + |a|) := by
            change |(Real.sqrt n)⁻¹ * score s a k ω| ≤ _
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)]
            exact mul_le_mul_of_nonneg_left (score_bound s a hsq k ω) (by positivity)
          simp [not_lt_of_ge ((hd.trans_lt hn).le)]
        unfold Row.tail
        rw [heq, condExp_zero]
      exact Eventually.of_forall fun ω => by simp [Row.lindeberg, hzero']
    exact TendstoInMeasure.congr' (hevent.mono fun _ h => h.symm) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds))

/-- The martingale array hypotheses follow from the fair signs, and a nonconstant bounded
endpoint term transfers the terminal Gaussian law to the coboundary-adjusted scores. -/
theorem heteroskedastic_coboundary_limit {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] (s : ℕ → Ω → ℝ)
    (hs : ∀ k, StronglyMeasurable (s k)) (hi : iIndepFun s μ)
    (hident : ∀ k, IdentDistrib (s k) (s 0) μ μ)
    (hzero : ∀ k, (∫ ω, s k ω ∂μ) = 0) (hsq : ∀ j ω, s j ω ^ 2 = 1) (a : ℝ)
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 (1 + a ^ 2).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      ∑ k ∈ Finset.range n, (score s a k ω + s k ω - s (k + 1) ω)) atTop Z (fun _ => μ) μ' := by
  have H := terminal_tendstoInDistribution (row s hs hi hzero hsq a)
    (rows_stabilize s hs hi hident hzero hsq a) Z hZ
  have hlimit : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, score s a k ω) atTop Z
      (fun _ => μ) μ' := by
    refine H.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    change (∑ k ∈ Finset.range n, (Real.sqrt n)⁻¹ * score s a k ω) =
      (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, score s a k ω
    rw [Finset.mul_sum]
  have hNorm (j : ℕ) : eLpNorm (s j) 2 μ ≤ 1 := by
    calc
      _ ≤ eLpNorm (fun _ : Ω => (1 : ℝ)) 2 μ :=
        eLpNorm_mono_ae (hs j).aestronglyMeasurable
          (Eventually.of_forall fun ω => by simp [Real.norm_eq_abs, sign_abs _ (hsq j ω)])
      _ = _ := by rw [eLpNorm_const' _ (by norm_num) (by norm_num)]; simp
  apply Econometrics.Statistics.tendstoInDistribution_coboundary (score s a) s Z hlimit
    (Econometrics.Statistics.tendstoInMeasure_coboundary_of_uniform_eLpNorm s 1 (by simp) hNorm)
  intro n
  have hS (j : ℕ) := (hs j).measurable
  fun_prop

end Econometrics.Statistics.MartingaleArray.Examples






