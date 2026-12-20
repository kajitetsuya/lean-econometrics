module

public import Econometrics.Statistics.Sampling.LikelihoodScore
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local likelihood ratios along fixed directions -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory

namespace Econometrics

variable {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {ν : Measure Ω} {P : Measure S} [IsProbabilityMeasure P]
  {E : DominatedExperiment (Fin d → ℝ) Ω ν} {θ₀ : Fin d → ℝ} {s : Fin d → Ω → ℝ}

noncomputable def localParameter (θ₀ h : Fin d → ℝ) (n : ℕ) : Fin d → ℝ :=
  θ₀ + localScale n • h

theorem tendsto_localScale : Tendsto localScale atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    simpa [localScale] using (Real.sqrt_pos.2 hn').ne'

/-- Log likelihood ratio from the chosen common product densities. -/
noncomputable def localLogLikelihood (E : DominatedExperiment (Fin d → ℝ) Ω ν)
    (θ₀ h : Fin d → ℝ) (X : ℕ → S → Ω) (n : ℕ) (z : S) : ℝ :=
  ∑ i ∈ Finset.range n, E.singleLogRatio (localParameter θ₀ h n) θ₀ (X i z)

omit [MeasurableSpace S] in
theorem localLogLikelihood_zero_shift (E : DominatedExperiment (Fin d → ℝ) Ω ν)
    (θ₀ : Fin d → ℝ) (X : ℕ → S → Ω) (n : ℕ) (z : S) :
    localLogLikelihood E θ₀ 0 X n z = 0 := by
  unfold localLogLikelihood
  apply Finset.sum_eq_zero
  intro i _
  by_cases hx : E.root θ₀ (X i z) = 0
  · simp [localParameter, DominatedExperiment.singleLogRatio, hx]
  · simp [localParameter, DominatedExperiment.singleLogRatio, div_self hx]

omit [IsProbabilityMeasure P] in
/-- On the event where no coordinate ratio vanishes, the version used for the
local expansion equals the log of the product Radon–Nikodym derivative. -/
theorem localLogLikelihood_eq_llr_on_positive (E : DominatedExperiment (Fin d → ℝ) Ω ν)
    (θ₀ h : Fin d → ℝ) (X : ℕ → S → Ω) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (E.law θ₀) P) (n : ℕ) :
    ∀ᵐ z ∂P, (∀ i < n, E.ratioDensity (localParameter θ₀ h n) θ₀ (X i z) ≠ 0) →
      localLogLikelihood E θ₀ h X n z =
        llr (Measure.pi fun _ : Fin n ↦ E.law (localParameter θ₀ h n))
          (Measure.pi fun _ : Fin n ↦ E.law θ₀) (fun i ↦ X i z) := by
  let P₀ := Measure.pi fun _ : Fin n ↦ E.law θ₀
  let Q := Measure.pi fun _ : Fin n ↦ E.law (localParameter θ₀ h n)
  let T : S → (Fin n → Ω) := fun z i ↦ X i z
  let f := E.ratioDensity (localParameter θ₀ h n) θ₀
  have hT : HasLaw T P₀ P := by
    refine ⟨aemeasurable_pi_iff.2 (fun i ↦ (hLaw i).aemeasurable), ?_⟩
    exact ((hInd.precomp Fin.val_injective).map_fun_eq_pi_map
      (fun i : Fin n ↦ (hLaw i).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i : Fin n ↦ (hLaw i).map_eq))
  have hproduct : Measurable (fun x : Fin n → Ω ↦ ∏ i, f (x i)) :=
    Finset.measurable_prod _ (fun i _ ↦ (E.measurable_ratioDensity _ _).comp
      (measurable_pi_apply i))
  have hpred : Measurable (fun x : Fin n → Ω ↦ Q.rnDeriv P₀ x = ∏ i, f (x i)) :=
    measurableSet_setOfPred.1 (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) hproduct)
  have hRD : (fun z ↦ Q.rnDeriv P₀ (T z)) =ᵐ[P] fun z ↦ ∏ i, f (T z i) :=
    (hT.ae_iff hpred).2 (E.rnDeriv_pi_ratio _ _ n)
  filter_upwards [hRD] with z hz hpos
  change localLogLikelihood E θ₀ h X n z = Real.log (Q.rnDeriv P₀ (T z)).toReal
  rw [hz, log_productDensity (fun i : Fin n ↦ f (T z i))
    (fun i ↦ hpos i i.isLt) (fun _ ↦ ENNReal.ofReal_ne_top)]
  let F : ℕ → ℝ := fun i ↦ Real.log (f (X i z)).toReal
  change localLogLikelihood E θ₀ h X n z = ∑ i : Fin n, F i
  rw [Fin.sum_univ_eq_sum_range F]
  apply Finset.sum_congr rfl
  intro i _
  show Real.log ((E.root (localParameter θ₀ h n) (X i z) / E.root θ₀ (X i z)) ^ 2) =
    Real.log (ENNReal.ofReal ((E.root (localParameter θ₀ h n) (X i z) /
      E.root θ₀ (X i z)) ^ 2)).toReal
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_zero_of_nonneg_mean
    (Y : ℕ → S → ℝ) (hnonneg : ∀ n z, 0 ≤ Y n z) (hint : ∀ n, Integrable (Y n) P)
    (hm : Tendsto (fun n ↦ ∫ z, Y n z ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((∫ z, Y n z ∂P) / ε)) atTop (𝓝 0) := by
    have ht := hm.div_const ε
    rw [zero_div] at ht
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun n ↦ ?_
  rw [← integral_div]
  refine ((hint n).div_const ε).measure_le_integral
    (Eventually.of_forall fun z ↦ div_nonneg (hnonneg n z) hε.le) ?_
  intro z hz
  change ε ≤ ‖Y n z - 0‖ at hz
  rw [sub_zero, Real.norm_of_nonneg (hnonneg n z)] at hz
  exact (le_div_iff₀ hε).2 (by simpa)

private theorem iid_normalizedCenteredSum_op
    (X : ℕ → S → Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hInd : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) μ P)
    (e : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (e n)) (hLp : ∀ n, MemLp (e n) 2 μ)
    (herr : Tendsto (fun n ↦ ∫ x, e n x ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n z ↦ localScale n * ∑ i ∈ Finset.range n, (e n (X i z) - ∫ x, e n x ∂μ))
      atTop (fun _ ↦ 0) := by
  let Z : ℕ → ℕ → S → ℝ := fun n i z ↦
    localScale n * (e n (X i z) - ∫ x, e n x ∂μ)
  have hZlp (n i : ℕ) : MemLp (Z n i) 2 P :=
    (((hLaw i).memLp_fun_comp (hLp n)).sub (memLp_const _)).const_mul _
  have hZmean (n i : ℕ) : (∫ z, Z n i z ∂P) = 0 := by
    have hE : (∫ z, e n (X i z) ∂P) = ∫ x, e n x ∂μ :=
      (hLaw i).integral_comp (hmeas n).aestronglyMeasurable
    unfold Z
    rw [integral_const_mul, integral_sub ((hLaw i).integrable_fun_comp ((hLp n).integrable
      (by norm_num))) (integrable_const _), integral_const, probReal_univ, one_smul,
      hE, sub_self, mul_zero]
  have hvar (n i : ℕ) :
      Var[Z n i; P] ≤ localScale n ^ 2 * ∫ x, e n x ^ 2 ∂μ := by
    let U : S → ℝ := fun z ↦ e n (X i z)
    have hU : MemLp U 2 P := (hLaw i).memLp_fun_comp (hLp n)
    change Var[fun z ↦ localScale n * (U z - ∫ x, e n x ∂μ); P] ≤ _
    rw [variance_const_mul (X := fun z ↦ U z - ∫ x, e n x ∂μ),
      variance_sub_const hU.aestronglyMeasurable]
    refine mul_le_mul_of_nonneg_left (variance_le_expectation_sq hU.aestronglyMeasurable
      |>.trans_eq ?_) (sq_nonneg _)
    exact (hLaw i).integral_comp ((hmeas n).pow_const 2).aestronglyMeasurable
  let Y : ℕ → S → ℝ := fun n z ↦ ∑ i ∈ Finset.range n, Z n i z
  have hYlp (n : ℕ) : MemLp (Y n) 2 P :=
    memLp_finsetSum (Finset.range n) (fun i _ ↦ hZlp n i)
  have hYmean (n : ℕ) : (∫ z, Y n z ∂P) = 0 := by
    simp [Y, integral_finsetSum _ (fun i _ ↦ (hZlp n i).integrable (by norm_num)), hZmean]
  have hYi (n : ℕ) : iIndepFun (Z n) P :=
    hInd.comp (fun _ x ↦ localScale n * (e n x - ∫ y, e n y ∂μ))
      (fun _ ↦ ((hmeas n).sub_const _).const_mul _)
  have hYvar (n : ℕ) (hn : n ≠ 0) : Var[Y n; P] ≤ ∫ x, e n x ^ 2 ∂μ := by
    have hs := IndepFun.variance_sum (s := Finset.range n) (fun i _ ↦ hZlp n i)
      (fun i _ j _ hij ↦ (hYi n).indepFun hij)
    have hYeq : Y n = ∑ i ∈ Finset.range n, Z n i := by
      ext z
      simp [Y, Finset.sum_apply]
    rw [hYeq, hs]
    calc
      _ ≤ ∑ i ∈ Finset.range n, localScale n ^ 2 * ∫ x, e n x ^ 2 ∂μ :=
        Finset.sum_le_sum (fun i _ ↦ hvar n i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, localScale, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn), one_mul]
  have hy : TendstoInMeasure P Y atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((∫ x, e n x ^ 2 ∂μ) / ε ^ 2))
        atTop (𝓝 0) := by
      have ht := herr.div_const (ε ^ 2)
      rw [zero_div] at ht
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hc := meas_ge_le_variance_div_sq (hYlp n) hε
    rw [hYmean n] at hc
    simp_rw [Real.norm_eq_abs]
    exact hc.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (hYvar n hn.ne') (sq_nonneg _)))
  refine hy.congr_left (fun n ↦ Eventually.of_forall (fun z ↦ ?_))
  simp only [Y, Z, Finset.mul_sum]

omit [IsProbabilityMeasure P] in
private theorem iid_meanSquaredError_op
    (X : ℕ → S → Ω) (μ : Measure Ω)
    (hLaw : ∀ i, HasLaw (X i) μ P) (e : ℕ → Ω → ℝ) (hLp : ∀ n, MemLp (e n) 2 μ)
    (herr : Tendsto (fun n ↦ ∫ x, e n x ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n z ↦ (∑ i ∈ Finset.range n, e n (X i z) ^ 2) / n)
      atTop (fun _ ↦ 0) := by
  have hsq (n : ℕ) : Integrable (fun x ↦ e n x ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hLp n).aestronglyMeasurable).1 (hLp n)
  have hi (n i : ℕ) : Integrable (fun z ↦ e n (X i z) ^ 2) P :=
    (hLaw i).integrable_fun_comp (hsq n)
  refine tendstoInMeasure_zero_of_nonneg_mean _ (fun n z ↦ by positivity)
    (fun n ↦ (integrable_finsetSum _ (fun i _ ↦ hi n i)).div_const n) ?_
  refine herr.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have he (i : ℕ) : (∫ z, e n (X i z) ^ 2 ∂P) = ∫ x, e n x ^ 2 ∂μ :=
    (hLaw i).integral_comp (hsq n).aestronglyMeasurable
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ hi n i)]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit [IsProbabilityMeasure P] in
private theorem iid_meanScoreSquare
    (X : ℕ → S → Ω) (μ : Measure Ω)
    (hInd : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) μ P)
    (g : Ω → ℝ) (hgm : Measurable g) (hLp : MemLp g 2 μ) :
    ∀ᵐ z ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, g (X i z) ^ 2) / n)
      atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  let Y (i : ℕ) (z : S) := g (X i z) ^ 2
  let μY := μ.map (fun x ↦ g x ^ 2)
  have hYlaw (i : ℕ) : HasLaw (Y i) μY P :=
    (⟨(hgm.pow_const 2).aemeasurable, rfl⟩ :
      HasLaw (fun x ↦ g x ^ 2) μY μ).fun_comp (hLaw i)
  have hYind : iIndepFun Y P :=
    hInd.comp (fun _ x ↦ g x ^ 2) (fun _ ↦ hgm.pow_const 2)
  have hsq : Integrable (fun x ↦ g x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
  have hYint : Integrable (Y 0) P := (hLaw 0).integrable_fun_comp hsq
  have hYmean : (∫ z, Y 0 z ∂P) = ∫ x, g x ^ 2 ∂μ :=
    (hLaw 0).integral_comp hsq.aestronglyMeasurable
  have hIdent (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ⟨(hYlaw i).aemeasurable, (hYlaw 0).aemeasurable,
      (hYlaw i).map_eq.trans (hYlaw 0).map_eq.symm⟩
  simpa only [Y, hYmean] using strong_law_ae_real Y hYint
    (fun _ _ hij ↦ hYind.indepFun hij) hIdent

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_zero_of_abs_le (F G : ℕ → S → ℝ)
    (hG : TendstoInMeasure P G atTop (fun _ ↦ 0))
    (hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂P, |F n z| ≤ G n z) :
    TendstoInMeasure P F atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_norm.1 hG ε hε) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hbound] with n hn
  apply measure_mono_ae
  filter_upwards [hn] with z hz
  intro hz'
  simp only [sub_zero, Real.norm_eq_abs] at hz' ⊢
  exact hz'.trans (hz.trans (le_abs_self _))

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_zero_of_abs_le_on_good (F G M : ℕ → S → ℝ)
    (hG : TendstoInMeasure P G atTop (fun _ ↦ 0))
    (hM : TendstoInMeasure P M atTop (fun _ ↦ 0))
    (hbound : ∀ n, ∀ᵐ z ∂P, M n z < 1 → |F n z| ≤ G n z) :
    TendstoInMeasure P F atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have hsum := (tendstoInMeasure_iff_norm.1 hG ε hε).add
    (tendstoInMeasure_iff_norm.1 hM 1 zero_lt_one)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hbound n] with z hz
  intro hz'
  simp only [sub_zero, Real.norm_eq_abs, Set.mem_union] at hz' ⊢
  by_cases hm : M n z < 1
  · exact Or.inl (hz'.trans ((hz hm).trans (le_abs_self _)))
  · exact Or.inr ((le_of_not_gt hm).trans (le_abs_self _))

private theorem sum_squares_diff_le (n : ℕ) (a b : ℕ → ℝ) :
    |(∑ i ∈ Finset.range n, (a i + b i)^2) - ∑ i ∈ Finset.range n, b i ^ 2| ≤
      (∑ i ∈ Finset.range n, a i ^ 2) +
        2 * Real.sqrt (∑ i ∈ Finset.range n, a i ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range n, b i ^ 2) := by
  have heq :
      (∑ i ∈ Finset.range n, (a i + b i)^2) - ∑ i ∈ Finset.range n, b i ^ 2 =
        (∑ i ∈ Finset.range n, a i ^ 2) + 2 * ∑ i ∈ Finset.range n, a i * b i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
    (fun i ↦ |a i|) (fun i ↦ |b i|)
  simp only [sq_abs] at hCS
  rw [heq]
  calc
    _ ≤ |∑ i ∈ Finset.range n, a i ^ 2| + |2 * ∑ i ∈ Finset.range n, a i * b i| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ ↦ sq_nonneg (a i))),
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using hCS)

private noncomputable def sampleMax (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ((Finset.range n).sup fun i ↦ (|a i|).toNNReal : ℝ≥0)

private theorem sampleMax_nonneg (n : ℕ) (a : ℕ → ℝ) : 0 ≤ sampleMax n a :=
  NNReal.coe_nonneg _

private theorem abs_le_sampleMax (n : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    |a i| ≤ sampleMax n a := by
  have h := Finset.le_sup (f := fun j ↦ (|a j|).toNNReal) (Finset.mem_range.mpr hi)
  exact (Real.coe_toNNReal _ (abs_nonneg _)).symm ▸ NNReal.coe_le_coe.mpr h

private theorem sampleMax_le (n : ℕ) (a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < n, |a i| ≤ c) : sampleMax n a ≤ c := by
  rw [← Real.coe_toNNReal c hc]
  apply NNReal.coe_le_coe.mpr
  exact Finset.sup_le (fun i hi ↦ Real.toNNReal_mono (h i (Finset.mem_range.mp hi)))

private theorem sampleMax_le_sqrt_sum (n : ℕ) (a : ℕ → ℝ) :
    sampleMax n a ≤ Real.sqrt (∑ i ∈ Finset.range n, a i ^ 2) := by
  refine sampleMax_le _ _ (Real.sqrt_nonneg _) fun i hi ↦ Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_range.mpr hi)

private theorem sampleMax_add_le (n : ℕ) (a b : ℕ → ℝ) :
    sampleMax n (fun i ↦ a i + b i) ≤ sampleMax n a + sampleMax n b := by
  refine sampleMax_le _ _ (add_nonneg (sampleMax_nonneg _ _) (sampleMax_nonneg _ _)) fun i hi ↦ ?_
  exact (abs_add_le _ _).trans (add_le_add (abs_le_sampleMax n a hi) (abs_le_sampleMax n b hi))

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_sampleMax (n : ℕ) (a : ℕ → S → ℝ)
    (ha : ∀ i, AEMeasurable (a i) P) :
    AEMeasurable (fun z ↦ sampleMax n (fun i ↦ a i z)) P := by
  have hf (s : Finset ℕ) : AEMeasurable
      (fun z ↦ ((s.sup fun i ↦ (|a i z|).toNNReal : ℝ≥0) : ℝ)) P := by
    classical
    induction s using Finset.cons_induction with
    | empty => exact aemeasurable_const
    | cons i s hi ih =>
      have hc : AEMeasurable (fun z ↦ max |a i z| ((s.sup fun j ↦
          (|a j z|).toNNReal : ℝ≥0) : ℝ)) P :=
        (continuous_abs.measurable.comp_aemeasurable (ha i)).max ih
      simpa only [Finset.sup_cons, NNReal.coe_max, Real.coe_toNNReal _ (abs_nonneg _)] using hc
  exact hf _

private theorem localLog_taylor {w : ℝ} (hw : |w| ≤ 1) :
    |2 * Real.log (1 + w / 2) - (w - w ^ 2 / 4)| ≤ |w| * w ^ 2 := by
  have hu : |-w / 2| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ht := Real.abs_log_sub_add_sum_range_le hu 2
  have harg : (∑ i ∈ Finset.range 2, (-w / 2) ^ (i + 1) / ((i : ℝ) + 1)) +
      Real.log (1 - (-w / 2)) =
      (2 * Real.log (1 + w / 2) - (w - w ^ 2 / 4)) / 2 := by
    rw [show 1 - (-w / 2) = 1 + w / 2 by ring]
    norm_num [Finset.sum_range_succ]
    ring
  have hden : 0 < 1 - |-w / 2| := by linarith
  have hhalf : 1 / 2 ≤ 1 - |-w / 2| := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hb : |-w / 2| ^ (2 + 1) / (1 - |-w / 2|) ≤ |w| * w ^ 2 / 2 := by
    apply (div_le_iff₀ hden).2
    calc
      _ = |w| * w ^ 2 / 8 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ, div_pow, sq_abs]
        ring
      _ ≤ |w| * w ^ 2 / 2 * (1 / 2) := by
        have h : 0 ≤ |w| * w ^ 2 := by positivity
        linarith
      _ ≤ |w| * w ^ 2 / 2 * (1 - |-w / 2|) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
  rw [harg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  linarith [ht.trans hb]

private theorem tendsto_sampleMax_of_meanSq (a : ℕ → ℝ) (v : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, a i ^ 2) / n) atTop (𝓝 v)) :
    Tendsto (fun n ↦ sampleMax n (fun i ↦ localScale n * a i)) atTop (𝓝 0) := by
  let A := fun n : ℕ ↦ (∑ i ∈ Finset.range n, a i ^ 2) / n
  change Tendsto A atTop (𝓝 v) at h
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hsub : Tendsto (fun n : ℕ ↦ 1 - ((n + 1 : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    refine hsub.congr fun n ↦ ?_
    field_simp
    ring
  have hlast : Tendsto (fun n : ℕ ↦ a n ^ 2 / (n + 1)) atTop (𝓝 0) := by
    have h' : Tendsto (fun n : ℕ ↦ A (n + 1) - (n : ℝ) / (n + 1) * A n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (h.comp (tendsto_add_atTop_nat 1)).sub (hdiv.mul h)
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold A
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlast (ε ^ 2 / 4) (by positivity)
  have hhead : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range N, a i ^ 2) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (∑ i ∈ Finset.range N, a i ^ 2)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hhead (ε ^ 2 / 4) (by positivity)
  refine ⟨max M 1, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_succ_le
    (le_trans (le_max_right M 1) hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sampleMax_nonneg _ _)]
  have hmax : sampleMax n (fun i ↦ localScale n * a i) ≤ ε / 2 := by
    refine sampleMax_le _ _ (by positivity) fun i hi ↦ ?_
    have hscaled : (localScale n * a i) ^ 2 = a i ^ 2 / (n : ℝ) := by
      rw [mul_pow, localScale, inv_pow, Real.sq_sqrt hnpos.le, div_eq_mul_inv, mul_comm]
    have hb : a i ^ 2 / (n : ℝ) < ε ^ 2 / 4 := by
      by_cases hNi : N ≤ i
      · have hlim := hN i hNi
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlim
        refine lt_of_le_of_lt ?_ hlim
        have hle : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle
      · have hlim := hM n (le_trans (le_max_left M 1) hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlim
        refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hnpos.le) hlim
        exact Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (lt_of_not_ge hNi))
    have hbs : |localScale n * a i| ^ 2 < (ε / 2) ^ 2 := by
      rw [sq_abs, hscaled]
      nlinarith
    nlinarith [abs_nonneg (localScale n * a i)]
  exact hmax.trans_lt (by linarith)

set_option maxHeartbeats 360000 in
private theorem iid_rootIncrement_quadratic_and_max
    (X : ℕ → S → Ω) (μ : Measure Ω)
    (hInd : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) μ P)
    (W : ℕ → Ω → ℝ) (g : Ω → ℝ) (hgm : Measurable g) (hgLp : MemLp g 2 μ)
    (heLp : ∀ n : ℕ, MemLp (fun x ↦ Real.sqrt n * W n x - g x) 2 μ)
    (heLim : Tendsto (fun n : ℕ ↦ ∫ x, (Real.sqrt n * W n x - g x)^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n z ↦ ∑ i ∈ Finset.range n, W n (X i z) ^ 2) atTop
      (fun _ ↦ ∫ x, g x ^ 2 ∂μ) ∧
    TendstoInMeasure P (fun n z ↦ sampleMax n (fun i ↦ W n (X i z))) atTop (fun _ ↦ 0) := by
  let e (n : ℕ) (x : Ω) := Real.sqrt n * W n x - g x
  let a (n : ℕ) (z : S) (i : ℕ) := localScale n * e n (X i z)
  let b (n : ℕ) (z : S) (i : ℕ) := localScale n * g (X i z)
  let U (n : ℕ) (z : S) := ∑ i ∈ Finset.range n, a n z i ^ 2
  let V (n : ℕ) (z : S) := ∑ i ∈ Finset.range n, b n z i ^ 2
  let Q (n : ℕ) (z : S) := ∑ i ∈ Finset.range n, W n (X i z) ^ 2
  let I := ∫ x, g x ^ 2 ∂μ
  have hscale (n : ℕ) (hn : n ≠ 0) : localScale n * Real.sqrt n = 1 := by
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hscaleSq (n : ℕ) : localScale n ^ 2 = (n : ℝ)⁻¹ := by
    rw [localScale, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hw (n : ℕ) (hn : n ≠ 0) (z : S) (i : ℕ) :
      W n (X i z) = a n z i + b n z i := by
    unfold a b e
    rw [mul_sub, ← mul_assoc, hscale n hn, one_mul]
    ring
  have hsquares (n : ℕ) (u : ℕ → ℝ) :
      (∑ i ∈ Finset.range n, (localScale n * u i)^2) =
        (∑ i ∈ Finset.range n, u i ^ 2) / n := by
    simp only [mul_pow, ← Finset.mul_sum, hscaleSq]
    ring
  have hU : TendstoInMeasure P U atTop (fun _ ↦ 0) := by
    refine (iid_meanSquaredError_op X μ hLaw e heLp heLim)
      |>.congr_left (fun n ↦ Eventually.of_forall (fun z ↦ ?_))
    exact (hsquares n fun i ↦ e n (X i z)).symm
  have hV : TendstoInMeasure P V atTop (fun _ ↦ I) := by
    have hlln := iid_meanScoreSquare X μ hInd hLaw g hgm hgLp
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (Finset.aemeasurable_fun_sum (Finset.range n) (fun i _ ↦
        ((hgm.comp_aemeasurable (hLaw i).aemeasurable).const_mul (localScale n)).pow_const 2))
        |>.aestronglyMeasurable
    · filter_upwards [hlln] with z hz
      exact hz.congr (fun n ↦ (hsquares n fun i ↦ g (X i z)).symm)
  have hUV := Statistics.tendstoInMeasure_prod_const hU hV
  let qBound (n : ℕ) (z : S) := U n z + 2 * Real.sqrt (U n z) * Real.sqrt (V n z)
  have hqBound : TendstoInMeasure P qBound atTop (fun _ ↦ 0) := by
    simpa [qBound] using Statistics.tendstoInMeasure_continuousAt_const
      (f := fun z : ℝ × ℝ ↦ z.1 + 2 * Real.sqrt z.1 * Real.sqrt z.2) hUV (by fun_prop)
  have hQV : TendstoInMeasure P (fun n z ↦ Q n z - V n z) atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_zero_of_abs_le _ _ hqBound
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall fun z ↦ by
      simpa only [Q, V, qBound, U, hw n hn.ne'] using
        sum_squares_diff_le n (a n z) (b n z)
  have hQ : TendstoInMeasure P Q atTop (fun _ ↦ I) := by
    refine (Statistics.tendstoInMeasure_continuousAt_const
      (f := fun z : ℝ × ℝ ↦ z.1 + z.2)
      (Statistics.tendstoInMeasure_prod_const hQV hV) (by fun_prop)).congr
        (fun n ↦ Eventually.of_forall (fun z ↦ sub_add_cancel _ _))
        (Eventually.of_forall (fun _ ↦ zero_add _))
  let B (n : ℕ) (z : S) := sampleMax n (b n z)
  have hB : TendstoInMeasure P B atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (aemeasurable_sampleMax n (fun i z ↦ b n z i) (fun i ↦
        (hgm.comp_aemeasurable (hLaw i).aemeasurable).const_mul (localScale n))).aestronglyMeasurable
    · filter_upwards [iid_meanScoreSquare X μ hInd hLaw g hgm hgLp]
        with z hz
      exact tendsto_sampleMax_of_meanSq (fun i ↦ g (X i z)) I hz
  refine ⟨hQ, ?_⟩
  have hB' := Statistics.tendstoInMeasure_continuousAt_const
    (f := fun z : ℝ × ℝ ↦ Real.sqrt z.1 + z.2)
    (Statistics.tendstoInMeasure_prod_const hU hB) (by fun_prop)
  simp only [Real.sqrt_zero, zero_add] at hB'
  apply tendstoInMeasure_zero_of_abs_le _ _ hB'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact Eventually.of_forall (fun z ↦ by
    rw [abs_of_nonneg (sampleMax_nonneg _ _)]
    simp only [hw n hn.ne']
    exact (sampleMax_add_le n _ _).trans (add_le_add (sampleMax_le_sqrt_sum n (a n z)) le_rfl))

private theorem rootIncrement_sum_eq (μ : Measure Ω) [IsFiniteMeasure μ] (W g : Ω → ℝ)
    (hLg : MemLp g 2 μ) (hmean : (∫ x, g x ∂μ) = 0)
    (n : ℕ) (hn : n ≠ 0) (x : ℕ → Ω)
    (he : MemLp (fun z ↦ Real.sqrt n * W z - g z) 2 μ) :
    localScale n * ∑ i ∈ Finset.range n,
      ((Real.sqrt n * W (x i) - g (x i)) - ∫ y, (Real.sqrt n * W y - g y) ∂μ) =
        (∑ i ∈ Finset.range n, W (x i)) -
          localScale n * (∑ i ∈ Finset.range n, g (x i)) - (n : ℝ) * ∫ y, W y ∂μ := by
  have hscale : localScale n * Real.sqrt n = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hW : MemLp W 2 μ := by
    refine MemLp.ae_eq ?_ ((he.add hLg).const_mul (localScale n))
    exact Eventually.of_forall fun z ↦ by
      change localScale n * (Real.sqrt n * W z - g z + g z) = W z
      rw [sub_add_cancel, ← mul_assoc, hscale, one_mul]
  have hE : (∫ y, (Real.sqrt n * W y - g y) ∂μ) = Real.sqrt n * ∫ y, W y ∂μ := by
    rw [integral_sub ((hW.integrable (by norm_num)).const_mul _)
      (hLg.integrable (by norm_num)), integral_const_mul, hmean, sub_zero]
  have hS : localScale n * (∑ i ∈ Finset.range n, (Real.sqrt n * W (x i) - g (x i))) =
      (∑ i ∈ Finset.range n, W (x i)) - localScale n * (∑ i ∈ Finset.range n, g (x i)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, ← mul_assoc, hscale, one_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_sub, hS, hE]
  congr 1
  calc
    _ = (n : ℝ) * (localScale n * Real.sqrt n) * ∫ y, W y ∂μ := by ring
    _ = _ := by rw [hscale, mul_one]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem sample_logRemainder_op (L W : ℕ → Ω → ℝ) (X : ℕ → S → Ω)
    (hL : ∀ n x, L n x = 2 * Real.log (1 + W n x / 2))
    (hM : TendstoInMeasure P (fun n z ↦ sampleMax n (fun i ↦ W n (X i z))) atTop (fun _ ↦ 0))
    {v : ℝ} (hQ : TendstoInMeasure P (fun n z ↦ ∑ i ∈ Finset.range n, W n (X i z) ^ 2)
      atTop (fun _ ↦ v)) :
    TendstoInMeasure P (fun n z ↦ (∑ i ∈ Finset.range n, L n (X i z)) -
      ∑ i ∈ Finset.range n, (W n (X i z) - W n (X i z) ^ 2 / 4)) atTop (fun _ ↦ 0) := by
  let M := fun n z ↦ sampleMax n (fun i ↦ W n (X i z))
  have hMQ := Statistics.tendstoInMeasure_continuousAt_const
    (f := fun z : ℝ × ℝ ↦ z.1 * z.2)
    (Statistics.tendstoInMeasure_prod_const hM hQ) (by fun_prop)
  simp only [zero_mul] at hMQ
  apply tendstoInMeasure_zero_of_abs_le_on_good _ _ M hMQ hM
  intro n
  refine Eventually.of_forall fun z hn ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hw : |W n (X i z)| ≤ M n z :=
    abs_le_sampleMax n (fun j ↦ W n (X j z)) (Finset.mem_range.mp hi)
  rw [hL n (X i z)]
  exact (localLog_taylor (hw.trans hn.le)).trans
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem sample_zeroFactor_op (F : ℕ → Ω → ℝ≥0∞) (W : ℕ → Ω → ℝ)
    (X : ℕ → S → Ω) (hFW : ∀ n x, F n x = 0 → W n x = -2)
    (hM : TendstoInMeasure P (fun n z ↦ sampleMax n (fun i ↦ W n (X i z))) atTop (fun _ ↦ 0)) :
    Tendsto (fun n ↦ P {z | ∃ i < n, F n (X i z) = 0}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_norm.1 hM 1 zero_lt_one) (fun _ ↦ bot_le) fun n ↦ ?_
  apply measure_mono
  rintro z ⟨i, hi, hz⟩
  change (1 : ℝ) ≤ ‖sampleMax n (fun j ↦ W n (X j z)) - 0‖
  rw [sub_zero, Real.norm_of_nonneg (sampleMax_nonneg _ _)]
  have hm := abs_le_sampleMax n (fun j ↦ W n (X j z)) hi
  rw [hFW n _ hz, abs_neg, abs_of_nonneg zero_le_two] at hm
  exact one_le_two.trans hm

private theorem lan_add_quadratic_eq (w : ℕ → ℝ) (n : ℕ) (L C T I : ℝ)
    (hc : C = (∑ i ∈ Finset.range n, w i) - I - T) (q : ℝ) :
    (L - ∑ i ∈ Finset.range n, (w i - w i ^ 2 / 4)) + C + T -
      (∑ i ∈ Finset.range n, w i ^ 2) / 4 + q / 2 = L - I + q / 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_div, hc]
  ring

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_lan_terms {R C T Q : ℕ → S → ℝ} {I : ℝ}
    (hR : TendstoInMeasure P R atTop (fun _ ↦ 0))
    (hC : TendstoInMeasure P C atTop (fun _ ↦ 0))
    (hT : TendstoInMeasure P T atTop (fun _ ↦ -I / 4))
    (hQ : TendstoInMeasure P Q atTop (fun _ ↦ I)) :
    TendstoInMeasure P (fun n z ↦ R n z + C n z + T n z - Q n z / 4 + I / 2)
      atTop (fun _ ↦ 0) := by
  let f (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    p.1.1 + p.1.2 + p.2.1 - p.2.2 / 4 + I / 2
  have hf : Continuous f :=
    (((continuous_fst.fst.add continuous_fst.snd).add continuous_snd.fst).sub
      (continuous_snd.snd.div_const 4)).add continuous_const
  have hRC : TendstoInMeasure P (fun n z ↦ (R n z, C n z)) atTop (fun _ ↦ (0, 0)) :=
    Statistics.tendstoInMeasure_prod_const (E := ℝ) (F := ℝ) hR hC
  have hTQ : TendstoInMeasure P (fun n z ↦ (T n z, Q n z)) atTop (fun _ ↦ (-I / 4, I)) :=
    Statistics.tendstoInMeasure_prod_const (E := ℝ) (F := ℝ) hT hQ
  have hp : TendstoInMeasure P (fun n z ↦ ((R n z, C n z), (T n z, Q n z))) atTop
      (fun _ ↦ ((0, 0), (-I / 4, I))) :=
    Statistics.tendstoInMeasure_prod_const (E := ℝ × ℝ) (F := ℝ × ℝ) hRC hTQ
  have h := Statistics.tendstoInMeasure_continuousAt_const (f := f) hp hf.continuousAt
  change TendstoInMeasure P (fun n z ↦ R n z + C n z + T n z - Q n z / 4 + I / 2)
    atTop (fun _ ↦ 0 + 0 + (-I / 4) - I / 4 + I / 2) at h
  rw [show 0 + 0 + (-I / 4) - I / 4 + I / 2 = 0 by ring] at h
  exact h

namespace QuadraticMeanDifferentiable

theorem tendsto_local_rootIncrement_error (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, (Real.sqrt n *
      E.rootIncrement (localParameter θ₀ h n) θ₀ x - directionalScore s h x) ^ 2 ∂(E.law θ₀))
      atTop (𝓝 0) := by
  simpa [Function.comp_def, localParameter, localScale] using
    (D.tendsto_rootIncrement_error h).comp tendsto_localScale

theorem mean_local_rootIncrement (D : QuadraticMeanDifferentiable E θ₀ s) (h : Fin d → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ∫ x, E.rootIncrement (localParameter θ₀ h n) θ₀ x ∂(E.law θ₀))
      atTop (𝓝 (-directionalInformation E θ₀ s h / 4)) := by
  have hnorm := ((D.tendsto_rootDifferenceQuotient h).comp tendsto_localScale).norm.pow 2
  have hnorm' := hnorm.neg
  rw [D.directionalInformation_eq_derivative_norm]
  convert hnorm' using 2 with n
  · rw [E.integral_rootIncrement, Function.comp_apply]
    have hsq : (∫ x, (E.root (localParameter θ₀ h n) x - E.root θ₀ x) ^ 2 ∂ν) =
        ‖E.rootLp (localParameter θ₀ h n) - E.rootLp θ₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (E.rootLp (localParameter θ₀ h n)) (E.rootLp θ₀),
        E.rootLp_ae_eq (localParameter θ₀ h n), E.rootLp_ae_eq θ₀] with x hx h1 h0
      rw [Real.inner_apply, hx, Pi.sub_apply, h1, h0, pow_two]
    rw [hsq, ← localParameter, localScale, inv_inv]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  · ring

/-- Fixed-direction LAN for i.i.d. observations from the reference law. The
remainder is in probability under that law. The reference and local alternative
are dominated by the common measure, and either may have a zero density set. -/
theorem localLogLikelihood_lan_and_support (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) (X : ℕ → S → Ω) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (E.law θ₀) P) :
    (TendstoInMeasure P (fun n z ↦ localLogLikelihood E θ₀ h X n z -
      (∑ j, h j * centralSequence s X n z j) + directionalInformation E θ₀ s h / 2)
      atTop (fun _ ↦ 0)) ∧
    Tendsto (fun n ↦ P {z | ∃ i < n,
      E.ratioDensity (localParameter θ₀ h n) θ₀ (X i z) = 0}) atTop (𝓝 0) := by
  let μ := E.law θ₀
  let W (n : ℕ) (x : Ω) := E.rootIncrement (localParameter θ₀ h n) θ₀ x
  let g := directionalScore s h
  let e (n : ℕ) (x : Ω) := Real.sqrt n * W n x - g x
  let Q (n : ℕ) (z : S) := ∑ i ∈ Finset.range n, W n (X i z) ^ 2
  let I := directionalInformation E θ₀ s h
  have hWm (n : ℕ) : Measurable (W n) := by
    unfold W DominatedExperiment.rootIncrement
    exact (((E.measurable_root (localParameter θ₀ h n)).div
      (E.measurable_root θ₀)).sub_const 1).const_mul 2
  have hgm : Measurable g := D.measurable_directionalScore h
  have hem (n : ℕ) : Measurable (e n) := ((hWm n).const_mul _).sub hgm
  have heLp (n : ℕ) : MemLp (e n) 2 μ := by
    simpa [e, W, μ, localParameter, localScale] using
      D.rootIncrementError_memLp h (localScale n)
  let M (n : ℕ) (z : S) := sampleMax n (fun i ↦ W n (X i z))
  obtain ⟨hQ, hM⟩ := iid_rootIncrement_quadratic_and_max X μ hInd hLaw W g hgm
    (D.memLp_directionalScore h) heLp (D.tendsto_local_rootIncrement_error h)
  change TendstoInMeasure P Q atTop (fun _ ↦ I) at hQ
  change TendstoInMeasure P M atTop (fun _ ↦ 0) at hM
  have hSupport : Tendsto (fun n ↦ P {z | ∃ i < n,
      E.ratioDensity (localParameter θ₀ h n) θ₀ (X i z) = 0}) atTop (𝓝 0) :=
    sample_zeroFactor_op _ W X (fun n x hz ↦ by
      have hdiv : E.root (localParameter θ₀ h n) x / E.root θ₀ x = 0 := by
        rw [DominatedExperiment.ratioDensity, ENNReal.ofReal_eq_zero] at hz
        exact sq_eq_zero_iff.1 (le_antisymm hz (sq_nonneg _))
      unfold W DominatedExperiment.rootIncrement
      rw [hdiv]
      norm_num) hM
  let R (n : ℕ) (z : S) := localLogLikelihood E θ₀ h X n z -
    ∑ i ∈ Finset.range n, (W n (X i z) - W n (X i z) ^ 2 / 4)
  have hR : TendstoInMeasure P R atTop (fun _ ↦ 0) := by
    refine sample_logRemainder_op
      (fun n x ↦ E.singleLogRatio (localParameter θ₀ h n) θ₀ x) W X ?_ hM hQ
    intro n x
    have he : E.root (localParameter θ₀ h n) x / E.root θ₀ x = 1 + W n x / 2 := by
      unfold W DominatedExperiment.rootIncrement
      ring
    rw [DominatedExperiment.singleLogRatio, he, Real.log_pow]
    rfl
  let C (n : ℕ) (z : S) := localScale n *
    ∑ i ∈ Finset.range n, (e n (X i z) - ∫ x, e n x ∂μ)
  have hC : TendstoInMeasure P C atTop (fun _ ↦ 0) :=
    iid_normalizedCenteredSum_op X μ hInd hLaw e hem heLp
      (D.tendsto_local_rootIncrement_error h)
  let T (n : ℕ) (_ : S) := (n : ℝ) * ∫ x, W n x ∂μ
  have hT : TendstoInMeasure P T atTop (fun _ ↦ -I / 4) := by
    exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ D.mean_local_rootIncrement h)
  let G : ℕ → S → ℝ := fun n z ↦ R n z + C n z + T n z - Q n z / 4 + I / 2
  let F : ℕ → S → ℝ := fun n z ↦ localLogLikelihood E θ₀ h X n z -
    (∑ j, h j * centralSequence s X n z j) + I / 2
  have hG : TendstoInMeasure P G atTop (fun _ ↦ 0) :=
    tendstoInMeasure_lan_terms (I := I) hR hC hT hQ
  have hGF : ∀ᶠ n in atTop, G n =ᵐ[P] F n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall fun z ↦ by
      have hsum : C n z = (∑ i ∈ Finset.range n, W n (X i z)) -
          localScale n * (∑ i ∈ Finset.range n, g (X i z)) - T n z :=
        rootIncrement_sum_eq μ (W n) g (D.memLp_directionalScore h)
          (D.integral_directionalScore_eq_zero h) n hn.ne' (fun i ↦ X i z) (heLp n)
      have hE := lan_add_quadratic_eq (fun i ↦ W n (X i z)) n
        (localLogLikelihood E θ₀ h X n z) _ _ _ hsum I
      change G n z = localLogLikelihood E θ₀ h X n z - (∑ j, h j * centralSequence s X n z j) + I/2
      rw [directionalScore_centralSequence]
      exact hE
  exact ⟨hG.congr' hGF (Eventually.of_forall fun _ ↦ rfl), hSupport⟩

theorem localLogLikelihood_lan (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) (X : ℕ → S → Ω) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (E.law θ₀) P) :
    TendstoInMeasure P (fun n z ↦ localLogLikelihood E θ₀ h X n z -
      (∑ j, h j * centralSequence s X n z j) + directionalInformation E θ₀ s h / 2)
      atTop (fun _ ↦ 0) :=
  (D.localLogLikelihood_lan_and_support h X hInd hLaw).1

/-- LAN for the actual Radon–Nikodym log ratio of the finite product laws,
evaluated at the i.i.d. observations. -/
theorem localProductLogLikelihood_lan (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) (X : ℕ → S → Ω) (hInd : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (E.law θ₀) P) :
    TendstoInMeasure P (fun n z ↦
      llr (Measure.pi fun _ : Fin n ↦ E.law (localParameter θ₀ h n))
        (Measure.pi fun _ : Fin n ↦ E.law θ₀) (fun i ↦ X i z) -
      (∑ j, h j * centralSequence s X n z j) + directionalInformation E θ₀ s h / 2)
      atTop (fun _ ↦ 0) := by
  classical
  obtain ⟨hRem, hBad⟩ := D.localLogLikelihood_lan_and_support h X hInd hLaw
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have hlim := (tendstoInMeasure_iff_norm.1 hRem ε hε).add hBad
  simp only [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun n ↦ ?_
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [localLogLikelihood_eq_llr_on_positive E θ₀ h X hInd hLaw n] with z hz
  intro hz'
  by_cases hp : ∀ i < n, E.ratioDensity (localParameter θ₀ h n) θ₀ (X i z) ≠ 0
  · apply Or.inl
    change ε ≤ ‖(localLogLikelihood E θ₀ h X n z - (∑ j, h j * centralSequence s X n z j) +
      directionalInformation E θ₀ s h / 2) - 0‖
    rw [hz hp]
    exact hz'
  · apply Or.inr
    push Not at hp
    exact hp

end QuadraticMeanDifferentiable

end Econometrics
