module

public import Econometrics.Statistics.Sampling.Bartlett
public import Econometrics.Statistics.Sampling.IndependentFourthMoments
public import Econometrics.Statistics.Sampling.MovingAverageVariance
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Bartlett long-run variance for an equally weighted MA(1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter ENNReal
open scoped BigOperators ProbabilityTheory Topology ENNReal NNReal

namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Covariances vanish beyond the first lag for the two-innovation moving average. -/
theorem covariance_movingAverageScore_far
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (k h : ℕ) (hh : 2 ≤ h) :
    cov[movingAverageScore innovation k, movingAverageScore innovation (k + h); μ] = 0 := by
  have lp (i : ℕ) := (hident i).memLp_iff.mpr hLp
  have covZero {i j : ℕ} (hne : i ≠ j) :
      cov[innovation i, innovation j; μ] = 0 :=
    (hindep.indepFun hne).covariance_eq_zero (lp i) (lp j)
  unfold movingAverageScore
  rw [covariance_smul_left, covariance_smul_right,
    covariance_add_left (lp _) (lp _) ((lp _).add (lp _)),
    covariance_add_right (lp _) (lp _) (lp _),
    covariance_add_right (lp _) (lp _) (lp _),
    covZero (i := k) (j := k + h) (by omega),
    covZero (i := k) (j := k + h + 1) (by omega),
    covZero (i := k + 1) (j := k + h) (by omega),
    covZero (i := k + 1) (j := k + h + 1) (by omega)]
  ring

/-- Population lag covariances of the equally weighted MA(1) with innovation variance `v`. -/
noncomputable def movingAverageLagCovariance (v : ℝ) : ℕ → ℝ
  | 0 => v / 2
  | 1 => v / 4
  | _ + 2 => 0

/-- The full lag profile of the equally weighted MA(1) model. -/
theorem covariance_movingAverageScore_lag
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (k h : ℕ) :
    cov[movingAverageScore innovation k, movingAverageScore innovation (k + h); μ] =
      movingAverageLagCovariance Var[innovation 0; μ] h := by
  rcases h with _ | _ | h
  · have lp (i : ℕ) := (hident i).memLp_iff.mpr hLp
    have hScore : MemLp (movingAverageScore innovation k) 2 μ :=
      ((lp k).add (lp (k + 1))).const_smul (1 / 2 : ℝ)
    rw [Nat.add_zero, covariance_self hScore.aemeasurable]
    unfold movingAverageScore movingAverageLagCovariance
    rw [variance_smul, (hindep.indepFun (by omega : k ≠ k + 1)).variance_add (lp _) (lp _),
      (hident k).variance_eq, (hident (k + 1)).variance_eq]
    ring
  · exact covariance_movingAverageScore_succ innovation hindep hident hLp k
  · exact covariance_movingAverageScore_far innovation hindep hident hLp k (h + 2) (by omega)

private def lagInnovationSupport (t h : ℕ) : Finset ℕ := {t, t + 1, t + h, t + h + 1}

private def lagNeighbors (t h : ℕ) : Finset ℕ :=
  (lagInnovationSupport t h).biUnion fun i => {i, i - 1, i - h, i - h - 1}

private theorem lagNeighbors_card (t h : ℕ) : (lagNeighbors t h).card ≤ 16 := by
  unfold lagNeighbors
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ lagInnovationSupport t h, (4 : ℕ) :=
      Finset.sum_le_sum fun _ _ => Finset.card_le_four
    _ ≤ 16 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ Finset.card_le_four

private theorem disjoint_support_of_not_mem_lagNeighbors (t s h : ℕ)
    (hs : s ∉ lagNeighbors t h) :
    Disjoint (lagInnovationSupport t h) (lagInnovationSupport s h) := by
  refine Finset.disjoint_left.mpr fun i hi hj => hs ?_
  refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
  simp only [lagInnovationSupport, Finset.mem_insert, Finset.mem_singleton] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

omit [IsProbabilityMeasure μ] in
private theorem independent_lagProducts (innovation : ℕ → Ω → ℝ)
    (hIndep : iIndepFun innovation μ) (hMeas : ∀ t, AEMeasurable (innovation t) μ)
    (t s h : ℕ) (hs : s ∉ lagNeighbors t h) (γ : ℝ) :
    IndepFun
      (fun ω => movingAverageScore innovation t ω * movingAverageScore innovation (t + h) ω - γ)
      (fun ω => movingAverageScore innovation s ω * movingAverageScore innovation (s + h) ω - γ) μ := by
  let F (k : ℕ) (z : lagInnovationSupport k h → ℝ) :=
    (1 / 2 : ℝ) * (z ⟨k, by simp [lagInnovationSupport]⟩ +
      z ⟨k + 1, by simp [lagInnovationSupport]⟩) *
    ((1 / 2 : ℝ) * (z ⟨k + h, by simp [lagInnovationSupport]⟩ +
      z ⟨k + h + 1, by simp [lagInnovationSupport]⟩)) - γ
  have hF (k : ℕ) : Measurable (F k) := by unfold F; fun_prop
  apply (hIndep.indepFun_finset₀ _ _ (disjoint_support_of_not_mem_lagNeighbors t s h hs) hMeas).comp
    (hF t) (hF s)

/-- The moving average of centered innovations has zero mean. -/
theorem movingAverageScore_integral_zero (innovation : ℕ → Ω → ℝ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0) (t : ℕ) :
    (∫ ω, movingAverageScore innovation t ω ∂μ) = 0 := by
  have hlp (k : ℕ) := (hident k).memLp_iff.mpr hLp
  change (∫ ω, (1 / 2 : ℝ) * (innovation t ω + innovation (t + 1) ω) ∂μ) = 0
  rw [integral_const_mul, integral_add ((hlp t).integrable one_le_two)
    ((hlp (t + 1)).integrable one_le_two), (hident t).integral_eq,
    (hident (t + 1)).integral_eq, hCentered, add_zero, mul_zero]

private theorem integral_lagProduct (innovation : ℕ → Ω → ℝ)
    (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (t h : ℕ) :
    (∫ ω, movingAverageScore innovation t ω * movingAverageScore innovation (t + h) ω ∂μ) =
      movingAverageLagCovariance Var[innovation 0; μ] h := by
  have hlp (k : ℕ) := (hident k).memLp_iff.mpr hLp
  have hx (k : ℕ) : MemLp (movingAverageScore innovation k) 2 μ :=
    ((hlp k).add (hlp (k + 1))).const_smul (1 / 2 : ℝ)
  have hcov := covariance_movingAverageScore_lag innovation hIndep hident hLp t h
  rw [covariance_eq_sub (hx t) (hx (t + h))] at hcov
  simp only [movingAverageScore_integral_zero innovation hident hLp hCentered t, zero_mul,
    sub_zero] at hcov
  exact hcov

private instance : HolderTriple (4 : ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    have h : (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_two_mul_le {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    lpNorm (X * Y) 2 μ ≤ lpNorm X 4 μ * lpNorm Y 4 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hX.eLpNorm_ne_top hY.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := X) (f := Y) (by norm_num : (0 : ℝ≥0∞) < 2))

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_four_movingAverageScore (innovation : ℕ → Ω → ℝ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (k : ℕ) :
    lpNorm (movingAverageScore innovation k) 4 μ ≤ lpNorm (innovation 0) 4 μ := by
  unfold movingAverageScore
  rw [lpNorm_const_smul]
  have h := lpNorm_add_le ((hident k).memLp_iff.mpr hLp) (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    (g := innovation (k + 1))
  have he (i : ℕ) : lpNorm (innovation i) 4 μ = lpNorm (innovation 0) 4 μ := by
    simp only [← toReal_eLpNorm, (hident i).eLpNorm_eq]
  rw [he k, he (k + 1)] at h
  change ‖(1 / 2 : ℝ)‖ * _ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith

private theorem abs_movingAverageLagCovariance_le {v : ℝ} (hv : 0 ≤ v) (h : ℕ) :
    |movingAverageLagCovariance v h| ≤ v := by
  rcases h with _ | _ | h
  · simp only [movingAverageLagCovariance, abs_of_nonneg (by positivity : 0 ≤ v / 2)]
    linarith
  · simp only [movingAverageLagCovariance, abs_of_nonneg (by positivity : 0 ≤ v / 4)]
    linarith
  · simpa [movingAverageLagCovariance] using hv

/-- Oracle-centered lag estimate, using the same `n` normalization as the feasible
estimate. Apply this to scores whose population mean is zero. -/
noncomputable def bartlettOracleLag (score : ℕ → Ω → ℝ) (n h : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range (n - h), score t ω * score (t + h) ω) / n

/-- With finite fourth moments, the centered product fluctuations have at most
sixteen dependent partners per index. The resulting root mean-square lag error
has an (n)-independent constant, uniformly over the observed lags. -/
theorem bartlettOracleLag_movingAverage_error
    (innovation : ℕ → Ω → ℝ) (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n h : ℕ, 0 < n → h < n →
      lpNorm (fun ω => bartlettOracleLag (movingAverageScore innovation) n h ω -
        movingAverageLagCovariance Var[innovation 0; μ] h) 2 μ ≤ C / Real.sqrt n := by
  let v := Var[innovation 0; μ]
  let M := (lpNorm (innovation 0) 4 μ)^2 + v
  have hv : 0 ≤ v := variance_nonneg _ _
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) hv
  refine ⟨4 * M + v, by positivity, ?_⟩
  intro n h hn hh
  let X := movingAverageScore innovation
  let γ := movingAverageLagCovariance v h
  let Y (t : ℕ) (ω : Ω) := X t ω * X (t + h) ω - γ
  have innovLp (k : ℕ) := (hident k).memLp_iff.mpr hLp
  have hX (k : ℕ) : MemLp (X k) 4 μ :=
    ((innovLp k).add (innovLp (k + 1))).const_smul (1 / 2 : ℝ)
  have hY (k : ℕ) : MemLp (Y k) 2 μ := ((hX k).mul (hX (k + h))).sub (memLp_const _)
  have hMean (k : ℕ) : (∫ ω, Y k ω ∂μ) = 0 := by
    have hI : Integrable (fun ω => X k ω * X (k + h) ω) μ :=
      (((hX k).mul (hX (k + h)) : MemLp _ 2 μ).integrable one_le_two)
    unfold Y
    rw [integral_sub hI (integrable_const γ), integral_const, probReal_univ, one_smul]
    change (∫ ω, movingAverageScore innovation k ω * movingAverageScore innovation (k + h) ω ∂μ) -
      γ = 0
    rw [integral_lagProduct innovation hIndep hident (hLp.mono_exponent (by norm_num)) hCentered]
    exact sub_self _
  have hCross (t s : ℕ) (hs : s ∉ lagNeighbors t h) : (∫ ω, Y t ω * Y s ω ∂μ) = 0 := by
    have hi := independent_lagProducts innovation hIndep (fun i => (hident i).aemeasurable_fst)
      t s h hs γ
    exact (hi.integral_mul_eq_mul_integral (hY t).aestronglyMeasurable
      (hY s).aestronglyMeasurable).trans (by rw [hMean, zero_mul])
  have hDiag (t : ℕ) : (∫ ω, Y t ω ^ 2 ∂μ) ≤ M^2 := by
    have hNorm := (lpNorm_sub_le ((hX t).mul (hX (t + h)) : MemLp _ 2 μ) (by norm_num)
      (g := fun _ => γ)).trans (add_le_add (lpNorm_two_mul_le (hX t) (hX (t + h))) (le_refl _))
    rw [lpNorm_const' (by norm_num) (by norm_num)] at hNorm
    simp only [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs] at hNorm
    have hProd : lpNorm (X t) 4 μ * lpNorm (X (t + h)) 4 μ ≤
        (lpNorm (innovation 0) 4 μ)^2 := by
      rw [pow_two]
      exact mul_le_mul (lpNorm_four_movingAverageScore innovation hident hLp t)
        (lpNorm_four_movingAverageScore innovation hident hLp (t + h))
        lpNorm_nonneg lpNorm_nonneg
    have hNormLe : lpNorm (Y t) 2 μ ≤ M :=
      hNorm.trans (add_le_add hProd (abs_movingAverageLagCovariance_le hv h))
    rw [lpNorm_two_eq_sqrt_second_moment (hY t).aestronglyMeasurable] at hNormLe
    have hhSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNormLe 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hhSq
  let S (ω : Ω) := ∑ t ∈ Finset.range (n - h), Y t ω
  have hS : MemLp S 2 μ := by
    simpa only [S, Finset.sum_apply] using memLp_finsetSum (Finset.range (n - h)) (fun i _ => hY i)
  have hVar : (∫ ω, S ω ^ 2 ∂μ) ≤ (n : ℝ) * 16 * M^2 := by
    apply (second_moment_sum_le_of_support Y (Finset.range (n - h)) (fun t => lagNeighbors t h)
      16 (M^2) (sq_nonneg _) (fun i _ => hY i) (fun i _ => lagNeighbors_card i h)
      (fun i _ j _ => hCross i j) (fun i _ => hDiag i)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simp) (by norm_num)) (sq_nonneg M)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hRoot : (Real.sqrt (n : ℝ))^2 = n := Real.sq_sqrt hnR.le
  have hSNorm : lpNorm S 2 μ ≤ (4 * M) * Real.sqrt n := by
    rw [lpNorm_two_eq_sqrt_second_moment hS.aestronglyMeasurable]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow, hRoot]
    convert hVar using 1
    ring
  have hBias : |(h : ℝ) / n * γ| ≤ v / Real.sqrt n := by
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hn.ne')
    have hnr : Real.sqrt (n : ℝ) ≤ n :=
      (Real.sqrt_le_left hnR.le).mpr (by nlinarith)
    have hden : v / n ≤ v / Real.sqrt n := div_le_div_of_nonneg_left hv hr hnr
    rcases h with _ | _ | h
    · simpa using div_nonneg hv hr.le
    · calc
        _ = (v / 4) / n := by
          simp only [Nat.zero_add, Nat.cast_one, γ, movingAverageLagCovariance]
          rw [abs_of_nonneg (by positivity)]
          ring
        _ ≤ v / n := div_le_div_of_nonneg_right (by linarith) hnR.le
        _ ≤ _ := hden
    · simpa [γ, movingAverageLagCovariance] using div_nonneg hv hr.le
  have hEq : (fun ω => bartlettOracleLag X n h ω - γ) =
      (fun ω => S ω / n) - fun _ => (h : ℝ) / n * γ := by
    ext ω
    have hCast : ((n - h : ℕ) : ℝ) = (n : ℝ) - h := Nat.cast_sub hh.le
    simp only [bartlettOracleLag, S, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Pi.sub_apply, hCast]
    field_simp [hnR.ne']
    ring
  change lpNorm (fun ω => bartlettOracleLag X n h ω - γ) 2 μ ≤ _
  rw [hEq]
  have hSDiv : MemLp (fun ω => S ω / n) 2 μ := by
    simpa only [div_eq_mul_inv] using hS.mul_const (n : ℝ)⁻¹
  apply (lpNorm_sub_le hSDiv (by norm_num)).trans
  rw [lpNorm_fun_div_natCast hn.ne', lpNorm_const' (by norm_num) (by norm_num)]
  simp only [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs]
  calc
    _ ≤ (4 * M * Real.sqrt n) / n + v / Real.sqrt n :=
      add_le_add (div_le_div_of_nonneg_right hSNorm hnR.le) hBias
    _ = _ := by
      rw [add_div]
      congr 1
      apply (div_eq_div_iff hnR.ne' hr.ne').2
      calc
        _ = 4 * M * (Real.sqrt n)^2 := by ring
        _ = _ := by rw [hRoot]

private noncomputable def truncatedMean (X : ℕ → Ω → ℝ) (n m a : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range m, X (t + a) ω) / n

omit [IsProbabilityMeasure μ] in
private theorem memLp_truncatedMean (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 4 μ)
    (n m a : ℕ) : MemLp (truncatedMean X n m a) 4 μ := by
  have h := memLp_finsetSum (Finset.range m) (fun i _ => hX (i + a))
  change MemLp (fun ω => (∑ t ∈ Finset.range m, X (t + a) ω) / n) 4 μ
  simpa only [div_eq_mul_inv] using h.mul_const (n : ℝ)⁻¹

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_truncatedMean_le (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 4 μ)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, lpNorm (X i) 4 μ ≤ M)
    {n m : ℕ} (a : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    lpNorm (truncatedMean X n m a) 4 μ ≤ M := by
  change lpNorm (fun ω => (∑ t ∈ Finset.range m, X (t + a) ω) / n) 4 μ ≤ _
  rw [lpNorm_fun_div_natCast hn.ne']
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  have hSum := lpNorm_sum_le (s := Finset.range m) (f := fun i => X (i + a))
    (fun i _ => hX (i + a)) (by norm_num)
  have heq : (∑ t ∈ Finset.range m, X (t + a)) =
      fun ω => ∑ t ∈ Finset.range m, X (t + a) ω := by
    funext ω
    simp only [Finset.sum_apply]
  rw [heq] at hSum
  apply hSum.trans
  apply (Finset.sum_le_sum (g := fun _ => M) (fun i _ => hBound (i + a))).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hM

private theorem lpNorm_movingAverageMean_four_le (innovation : ℕ → Ω → ℝ)
    (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
      lpNorm (scoreSampleMean (movingAverageScore innovation) n) 4 μ ≤ K / Real.sqrt n := by
  let M₂ := ∫ ω, innovation 0 ω ^ 2 ∂μ
  let M₄ := ∫ ω, innovation 0 ω ^ 4 ∂μ
  let K := 1 + M₄ + 3 * M₂^2
  have hM₂ : 0 ≤ M₂ := integral_nonneg fun _ => sq_nonneg _
  have hM₄ : 0 ≤ M₄ := integral_nonneg fun _ => by positivity
  refine ⟨K, by positivity, ?_⟩
  intro n hn
  have hp (k : ℕ) := (hident k).memLp_iff.mpr hLp
  have h₂ (k : ℕ) : (∫ ω, innovation k ω ^ 2 ∂μ) = M₂ :=
    ((hident k).comp (u := fun x : ℝ => x ^ (2 : ℕ)) (by fun_prop)).integral_eq
  have h₄ (k : ℕ) : (∫ ω, innovation k ω ^ 4 ∂μ) = M₄ :=
    ((hident k).comp (u := fun x : ℝ => x ^ (4 : ℕ)) (by fun_prop)).integral_eq
  have hb (a : ℕ) : lpNorm (truncatedMean innovation n n a) 4 μ ≤ K / Real.sqrt n :=
    lpNorm_four_independent_average_le (fun k => innovation (k + a))
      (hIndep.precomp (g := fun k => k + a) (fun _ _ h => Nat.add_right_cancel h))
      (fun k => hp (k + a)) (fun k => (hident (k + a)).integral_eq.trans hCentered)
      hM₂ hM₄ (fun k => (h₂ (k + a)).le) (fun k => (h₄ (k + a)).le) hn
  have heq : scoreSampleMean (movingAverageScore innovation) n =
      (1 / 2 : ℝ) • (truncatedMean innovation n n 0 + truncatedMean innovation n n 1) := by
    ext ω
    simp only [scoreSampleMean, movingAverageScore, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      truncatedMean, Nat.add_zero, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [heq, lpNorm_const_smul]
  have hadd := (lpNorm_add_le (memLp_truncatedMean innovation hp n n 0)
    (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (add_le_add (hb 0) (hb 1))
  calc
    _ ≤ (1 / 2 : ℝ) * (K / Real.sqrt n + K / Real.sqrt n) := by
      simpa using mul_le_mul_of_nonneg_left hadd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = _ := by ring

/-- Estimating the common mean costs at most a constant times (1/√n) in root
mean-square error, uniformly over lags of the equally weighted MA(1). -/
theorem bartlettSampleLag_movingAverage_meanCorrection
    (innovation : ℕ → Ω → ℝ) (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n h : ℕ, 0 < n →
      lpNorm (fun ω => bartlettSampleLag (movingAverageScore innovation) n h ω -
        bartlettOracleLag (movingAverageScore innovation) n h ω) 2 μ ≤ C / Real.sqrt n := by
  let X := movingAverageScore innovation
  let M := lpNorm (innovation 0) 4 μ
  have hM : 0 ≤ M := lpNorm_nonneg
  obtain ⟨K, hK, hMeanBound⟩ := lpNorm_movingAverageMean_four_le innovation hIndep hident hLp hCentered
  refine ⟨3 * M * K, by positivity, ?_⟩
  intro n h hn
  let A := scoreSampleMean X n
  let L := truncatedMean X n (n - h) 0
  let R := truncatedMean X n (n - h) h
  let c : ℝ := ((n - h : ℕ) : ℝ) / n
  have hX (k : ℕ) : MemLp (X k) 4 μ :=
    (((hident k).memLp_iff.mpr hLp).add ((hident (k + 1)).memLp_iff.mpr hLp)).const_smul _
  have hXBound := lpNorm_four_movingAverageScore innovation hident hLp
  have hL := memLp_truncatedMean X hX n (n - h) 0
  have hR := memLp_truncatedMean X hX n (n - h) h
  have haeq : A = truncatedMean X n n 0 := by ext ω; simp [A, truncatedMean, scoreSampleMean]
  have hA : MemLp A 4 μ := by
    rw [haeq]
    exact memLp_truncatedMean X hX n n 0
  have hU : lpNorm A 4 μ ≤ M := by
    rw [haeq]
    exact lpNorm_truncatedMean_le X hX hM hXBound 0 hn le_rfl
  have hLb : lpNorm L 4 μ ≤ M :=
    lpNorm_truncatedMean_le X hX hM hXBound 0 hn (Nat.sub_le _ _)
  have hRb : lpNorm R 4 μ ≤ M :=
    lpNorm_truncatedMean_le X hX hM hXBound h hn (Nat.sub_le _ _)
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : c ≤ 1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
    simp
  have hf : (fun ω => bartlettSampleLag X n h ω - bartlettOracleLag X n h ω) =
      c • (A * A) - (A * L + A * R) := by
    ext ω
    have hterm (t : ℕ) :
        (X t ω - A ω) * (X (t + h) ω - A ω) =
        X t ω * X (t + h) ω - A ω * X t ω - A ω * X (t + h) ω + A ω * A ω := by ring
    change (∑ t ∈ Finset.range (n - h), (X t ω - A ω) * (X (t + h) ω - A ω)) / n -
      (∑ t ∈ Finset.range (n - h), X t ω * X (t + h) ω) / n =
      c * (A ω * A ω) - (A ω * L ω + A ω * R ω)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [c, L, R, truncatedMean, Nat.add_zero]
    ring
  have hMA : lpNorm A 4 μ ≤ K / Real.sqrt n := hMeanBound n hn
  have hErrA : lpNorm (A * A) 2 μ ≤ K / Real.sqrt n * M :=
    (lpNorm_two_mul_le hA hA).trans (mul_le_mul hMA hU lpNorm_nonneg
      (div_nonneg hK (Real.sqrt_nonneg _)))
  have hErrL : lpNorm (A * L) 2 μ ≤ K / Real.sqrt n * M :=
    (lpNorm_two_mul_le hA hL).trans (mul_le_mul hMA hLb lpNorm_nonneg
      (div_nonneg hK (Real.sqrt_nonneg _)))
  have hErrR : lpNorm (A * R) 2 μ ≤ K / Real.sqrt n * M :=
    (lpNorm_two_mul_le hA hR).trans (mul_le_mul hMA hRb lpNorm_nonneg
      (div_nonneg hK (Real.sqrt_nonneg _)))
  have hpAA : MemLp (A * A) 2 μ := hA.mul hA
  have hpAL : MemLp (A * L) 2 μ := hA.mul hL
  change lpNorm (fun ω => bartlettSampleLag X n h ω - bartlettOracleLag X n h ω) 2 μ ≤ _
  rw [hf]
  apply (lpNorm_sub_le (hpAA.const_smul c) (by norm_num)).trans
  apply (add_le_add le_rfl (lpNorm_add_le hpAL (by norm_num))).trans
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc₀]
  have hFirst : c * lpNorm (A * A) 2 μ ≤ K / Real.sqrt n * M :=
    (mul_le_of_le_one_left lpNorm_nonneg hc₁).trans hErrA
  have he : 3 * M * K / Real.sqrt n = 3 * (K / Real.sqrt n * M) := by ring
  rw [he]
  linarith

omit [IsProbabilityMeasure μ] in
/-- Finite score fourth moments ensure that every sample lag is square-integrable. -/
theorem memLp_bartlettSampleLag_of_score (score : ℕ → Ω → ℝ)
    (hScore : ∀ t, MemLp (score t) 4 μ) (n h : ℕ) :
    MemLp (bartlettSampleLag score n h) 2 μ := by
  have hMean : MemLp (scoreSampleMean score n) 4 μ := by
    have hh := memLp_truncatedMean score hScore n n 0
    change MemLp (fun ω => (∑ i ∈ Finset.range n, score (i + 0) ω) / n) 4 μ at hh
    exact hh
  have hp (t : ℕ) : MemLp (fun ω => (score t ω - scoreSampleMean score n ω) *
      (score (t + h) ω - scoreSampleMean score n ω)) 2 μ :=
    ((hScore t).sub hMean).mul ((hScore (t + h)).sub hMean)
  have hs := (memLp_finsetSum (Finset.range (n - h)) (fun i _ => hp i)).mul_const (n : ℝ)⁻¹
  change MemLp (fun ω => (∑ t ∈ Finset.range (n - h),
      (score t ω - scoreSampleMean score n ω) * (score (t + h) ω - scoreSampleMean score n ω)) /
    n) 2 μ
  simpa only [div_eq_mul_inv] using hs

/-- The feasible sample lag covariance has uniformly bounded root mean-square
error of order (1/√n), including the estimated-mean correction. -/
theorem bartlettSampleLag_movingAverage_error
    (innovation : ℕ → Ω → ℝ) (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n h : ℕ, 0 < n → h < n →
      lpNorm (fun ω => bartlettSampleLag (movingAverageScore innovation) n h ω -
        movingAverageLagCovariance Var[innovation 0; μ] h) 2 μ ≤ C / Real.sqrt n := by
  let X := movingAverageScore innovation
  have hX (k : ℕ) : MemLp (X k) 4 μ :=
    (((hident k).memLp_iff.mpr hLp).add ((hident (k + 1)).memLp_iff.mpr hLp)).const_smul _
  obtain ⟨A, hA, hOracle⟩ := bartlettOracleLag_movingAverage_error innovation hIndep hident hLp hCentered
  obtain ⟨D, hD, hCorrect⟩ :=
    bartlettSampleLag_movingAverage_meanCorrection innovation hIndep hident hLp hCentered
  refine ⟨D + A, by positivity, ?_⟩
  intro n h hn hh
  have hSample := memLp_bartlettSampleLag_of_score X hX n h
  have hOracleMem : MemLp (bartlettOracleLag X n h) 2 μ := by
    have hp (t : ℕ) : MemLp (fun ω => X t ω * X (t + h) ω) 2 μ := (hX t).mul (hX (t + h))
    have hs := (memLp_finsetSum (Finset.range (n - h)) (fun i _ => hp i)).mul_const (n : ℝ)⁻¹
    change MemLp (fun ω => (∑ t ∈ Finset.range (n - h), X t ω * X (t + h) ω) / n) 2 μ
    simpa only [div_eq_mul_inv] using hs
  apply (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hSample hOracleMem (by norm_num)).trans
  rw [add_div]
  exact add_le_add (hCorrect n h hn) (hOracle n h hn hh)

/-- For fixed window length, the Bartlett limit attenuates the first autocovariance. -/
theorem bartlettLagSum_movingAverage (v : ℝ) (B : ℕ) (hB : 0 < B) :
    bartlettLagSum (movingAverageLagCovariance v) B =
      v / 2 + bartlettWeight B 1 * (v / 2) := by
  by_cases h : B = 1
  · subst B
    norm_num [bartlettLagSum, bartlettLagWeight, bartlettWeight, movingAverageLagCovariance]
  · have h2 : 2 ≤ B := by omega
    unfold bartlettLagSum
    rw [← Finset.sum_subset (Finset.range_mono h2)]
    · simp [Finset.sum_range_succ, bartlettLagWeight, movingAverageLagCovariance,
        show bartlettWeight B 0 = 1 by
          simp [bartlettWeight, (Nat.cast_pos.mpr hB).ne']]
      ring
    · intro i _ hi
      have hi' : 2 ≤ i := Nat.le_of_not_gt (fun hlt => hi (Finset.mem_range.mpr hlt))
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp [movingAverageLagCovariance]

/-- The sum of the population lag covariances, including both lag orientations. -/
theorem longRunVariance_movingAverage (v : ℝ) :
    (∑' h, (if h = 0 then (1 : ℝ) else 2) * movingAverageLagCovariance v h) = v := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, movingAverageLagCovariance]
    ring
  · intro i hi
    have hi' : 2 ≤ i := Nat.le_of_not_gt (fun hlt => hi (Finset.mem_range.mpr hlt))
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp [movingAverageLagCovariance]

/-- The feasible lag estimate has an (n)-independent mean-square error bound
uniformly over all lags in the observed prefix. -/
theorem bartlettSampleLag_movingAverage_meanSquareError
    (innovation : ℕ → Ω → ℝ) (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n h : ℕ, 0 < n → h < n →
      (∫ ω, (bartlettSampleLag (movingAverageScore innovation) n h ω -
        movingAverageLagCovariance Var[innovation 0; μ] h)^2 ∂μ) ≤ C / n := by
  obtain ⟨C, hC, hErr⟩ := bartlettSampleLag_movingAverage_error innovation hIndep hident hLp hCentered
  refine ⟨C^2, sq_nonneg _, ?_⟩
  intro n h hn hh
  have hX (k : ℕ) : MemLp (movingAverageScore innovation k) 4 μ :=
    (((hident k).memLp_iff.mpr hLp).add ((hident (k + 1)).memLp_iff.mpr hLp)).const_smul _
  have hm : AEStronglyMeasurable
      (fun ω => bartlettSampleLag (movingAverageScore innovation) n h ω -
        movingAverageLagCovariance Var[innovation 0; μ] h) μ :=
    ((memLp_bartlettSampleLag_of_score _ hX n h).sub (memLp_const _)).aestronglyMeasurable
  have he := hErr n h hn hh
  rw [lpNorm_two_eq_sqrt_second_moment hm] at he
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rwa [Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _), div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)] at hs

/-- The fixed-window MA(1) limit is generally smaller than the innovation variance.
At length one the lag-one contribution is zero. -/
theorem tendstoInMeasure_bartlettLRV_movingAverage_fixed
    (innovation : ℕ → Ω → ℝ) (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (B : ℕ) (hB : 0 < B) :
    TendstoInMeasure μ (fun n => bartlettLRV (movingAverageScore innovation) n B)
      atTop (fun _ => Var[innovation 0; μ] / 2 +
        bartlettWeight B 1 * (Var[innovation 0; μ] / 2)) := by
  let v := Var[innovation 0; μ]
  let X := movingAverageScore innovation
  have hX (k : ℕ) : MemLp (X k) 4 μ :=
    (((hident k).memLp_iff.mpr hLp).add ((hident (k + 1)).memLp_iff.mpr hLp)).const_smul _
  obtain ⟨C, _, hErr⟩ := bartlettSampleLag_movingAverage_error innovation hIndep hident hLp hCentered
  have hConst : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) := by
    have hRoot : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hRoot).const_mul C
  have hLimit := tendstoInMeasure_bartlettLRV_fixed X (movingAverageLagCovariance v) B
    (Eventually.of_forall fun n h _ => memLp_bartlettSampleLag_of_score X hX n h)
    (show ∀ h < B, _ from by
      intro h _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hConst
        (Eventually.of_forall fun _ => lpNorm_nonneg)
      filter_upwards [eventually_gt_atTop h] with n hn
      exact hErr n h (Nat.zero_lt_of_lt hn) hn)
  simpa only [bartlettLagSum_movingAverage v B hB, v] using hLimit

/-- With a growing window and bandwidth (o(√n)), Bartlett estimates the innovation
variance from the observed MA(1) scores. The primitive innovation moment is (L^4). -/
theorem tendstoInMeasure_bartlettLRV_movingAverage
    (innovation : ℕ → Ω → ℝ) (hIndep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (hCentered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (hRate : Tendsto (fun n => (B n : ℝ) / Real.sqrt n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n => bartlettLRV (movingAverageScore innovation) n (B n))
      atTop (fun _ => Var[innovation 0; μ]) := by
  let X := movingAverageScore innovation
  let γ := movingAverageLagCovariance Var[innovation 0; μ]
  have hX (k : ℕ) : MemLp (X k) 4 μ :=
    (((hident k).memLp_iff.mpr hLp).add ((hident (k + 1)).memLp_iff.mpr hLp)).const_smul _
  have hLen : ∀ᶠ n in atTop, B n ≤ n := by
    filter_upwards [(tendsto_order.mp hRate).2 1 (by norm_num), eventually_gt_atTop (0 : ℕ)]
      with n hSmall hn
    have hR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hRoot : Real.sqrt (n : ℝ) ≤ n := (Real.sqrt_le_left hR.le).mpr (by nlinarith)
    exact Nat.cast_le.mp (((div_lt_iff₀ (Real.sqrt_pos.2 hR)).mp hSmall).le.trans
      (by simpa using hRoot))
  have hSummable : Summable (fun h => |γ h|) := by
    apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro i hi
    have hi' : 2 ≤ i := Nat.le_of_not_gt (fun hlt => hi (Finset.mem_range.mpr hlt))
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp [γ, movingAverageLagCovariance]
  obtain ⟨C, hC, hErr⟩ := bartlettSampleLag_movingAverage_error innovation hIndep hident hLp hCentered
  have hGrowth : Tendsto (fun n => 2 * (B n : ℝ) * (C / Real.sqrt n)) atTop (𝓝 0) := by
    have he (n : ℕ) : 2 * (B n : ℝ) * (C / Real.sqrt n) = (2 * C) * ((B n : ℝ) / Real.sqrt n) := by
      simp only [div_eq_mul_inv]
      ring
    simpa only [he, mul_zero] using hRate.const_mul (2 * C)
  have hlim := tendstoInMeasure_bartlettLRV_growing X γ B (fun n => C / Real.sqrt n) hB hLen
    hSummable (Eventually.of_forall fun n h _ => memLp_bartlettSampleLag_of_score X hX n h)
    (show ∀ᶠ n in atTop, ∀ h < B n, _ from by
      filter_upwards [hLen, eventually_gt_atTop (0 : ℕ)] with n hn hPos h hh
      exact hErr n h hPos (hh.trans_le hn)) hGrowth
  simpa only [γ, longRunVariance_movingAverage] using hlim

end Econometrics.Statistics
