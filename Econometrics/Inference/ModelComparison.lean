module

public import Econometrics.Statistics.Testing.Maximum
public import Econometrics.Statistics.Sampling.ProbabilityLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Studentized comparisons for a fixed model set

Local derivations from the joint limit in Hansen, Lunde and Nason (2011),
Lemma 2, pp. 466–467. Theorem 4, p. 467 is treated with strictly positive
limiting standard deviations. We use a fixed reference cutoff and make
no assertion about estimating it by resampling. Elimination is in probability.
-/

@[expose] public section

open MeasureTheory Filter Set Econometrics.Statistics
open scoped Topology

namespace Econometrics.Inference.ModelComparison

variable {I Ω Ω' : Type*}

/-- HLN (2011), p. 465, with scales for the root-n normalized contrasts. -/
noncomputable def score (X se : ℕ → Ω → I → ℝ) (n : ℕ) (ω : Ω) (i : I) : ℝ :=
  Real.sqrt n * X n ω i / se n ω i

/-- Strict maximum test, HLN (2011), pp. 465–466. -/
def reject (X se : ℕ → Ω → I → ℝ) (c : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ i, c < score X se n ω i}

variable [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X se : ℕ → Ω → I → ℝ} {θ σ : I → ℝ} {Z : Ω' → I → ℝ}

/-- Inputs to the local version of HLN (2011), Theorem 4, p. 467.
The joint limit can be singular and need not be normal. -/
structure Inputs (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (X se : ℕ → Ω → I → ℝ) (θ σ : I → ℝ) (Z : Ω' → I → ℝ) : Prop where
  clt : TendstoInDistribution (fun (n : ℕ) ω i => Real.sqrt n * (X n ω i - θ i))
    atTop Z (fun _ => μ) ν
  pos : ∀ i, 0 < σ i
  consistent : TendstoInMeasure μ se atTop (fun _ => σ)
  measurable : ∀ n, AEMeasurable (se n) μ

private theorem invScale (h : Inputs μ ν X se θ σ Z) :
    TendstoInMeasure μ (fun n ω i => (se n ω i)⁻¹) atTop (fun _ i => (σ i)⁻¹) := by
  apply tendstoInMeasure_continuousAt_const (f := fun x : I → ℝ => fun i => (x i)⁻¹)
    h.consistent
  exact continuousAt_pi.mpr fun i =>
    (continuous_apply i).continuousAt.inv₀ (h.pos i).ne'

private theorem measurableInv (h : Inputs μ ν X se θ σ Z) (n : ℕ) :
    AEMeasurable (fun ω i => (se n ω i)⁻¹) μ :=
  (show Measurable (fun x : I → ℝ => fun i => (x i)⁻¹) by fun_prop).comp_aemeasurable
    (h.measurable n)

/-- Local Slutsky step for HLN (2011), Theorem 4, p. 467. -/
theorem nullLimit (h : Inputs μ ν X se 0 σ Z) :
    TendstoInDistribution (score X se) atTop (fun ω i => Z ω i / σ i) (fun _ => μ) ν := by
  have ht := h.clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : (I → ℝ) × (I → ℝ) => fun i => x.1 i * x.2 i)
    (by fun_prop) (invScale h) (measurableInv h)
  unfold score
  simpa only [Pi.zero_apply, sub_zero, div_eq_mul_inv] using ht

/-- Local calibration for HLN (2011), Theorem 4, p. 467, assuming
atomless standardized marginals. No independence requirement. -/
theorem nullCalibration [Nonempty I] (h : Inputs μ ν X se 0 σ Z)
    (ha : ∀ i c, ν {ω | Z ω i / σ i = c} = 0) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    ∃ c, Tendsto (fun n => μ.real (reject X se c n)) atTop (𝓝 α) := by
  have hd := nullLimit h
  obtain ⟨c,hc⟩ := exists_joint_cutoff hd.aemeasurable_limit ha hα
  have ht := tendsto_measureReal_joint_le hd ha c
  rw [hc] at ht
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_sub_cancel] at hr
  refine ⟨c, hr.congr' (Eventually.of_forall fun n => ?_)⟩
  have eq : reject X se c n = {ω | ∀ i, score X se n ω i ≤ c}ᶜ := by
    ext ω
    simp [reject]
  dsimp only
  rw [eq, measureReal_compl₀, probReal_univ]
  exact (hd.forall_aemeasurable n).nullMeasurable
    (show MeasurableSet {x : I → ℝ | ∀ i, x i ≤ c} by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const)

private noncomputable def approx (X se : ℕ → Ω → I → ℝ) (θ : I → ℝ)
    (n : ℕ) (ω : Ω) (i : I) : ℝ :=
  (Real.sqrt n * (X n ω i - θ i) * (Real.sqrt n)⁻¹ + θ i) / se n ω i

private theorem approxLimit (h : Inputs μ ν X se θ σ Z) :
    TendstoInDistribution (approx X se θ) atTop (fun _ : Ω' => fun i => θ i / σ i)
      (fun _ => μ) ν := by
  have hr : TendstoInMeasure μ (fun (n : ℕ) _ => (Real.sqrt n)⁻¹) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  have ht := h.clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : (I → ℝ) × ℝ × (I → ℝ) => fun i => (x.1 i * x.2.1 + θ i) * x.2.2 i)
    (by fun_prop) (tendstoInMeasure_prod_const hr (invScale h))
    (fun n => aemeasurable_const.prodMk (measurableInv h n))
  unfold approx
  simpa only [mul_zero, zero_add, div_eq_mul_inv] using ht


private theorem close (h : Inputs μ ν X se θ σ Z) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ.real {ω | δ ≤ ‖approx X se θ n ω - (fun i => θ i / σ i)‖})
      atTop (𝓝 0) := by
  have hd := (approxLimit h).continuous_comp
    (g := fun x : I → ℝ => ‖x - (fun i => θ i / σ i)‖) (by fun_prop)
  have hb : (ν.map (fun _ : Ω' => (0 : ℝ))) (frontier (Ici δ)) = 0 := by
    apply measure_mono_null (frontier_Ici_subset δ)
    rw [Measure.map_apply measurable_const (measurableSet_singleton δ)]
    simp [Set.preimage, hδ.ne]
  simp only [Function.comp_def, sub_self, norm_zero] at hd
  simpa [hδ.not_ge] using tendsto_measureReal_acceptance hd measurableSet_Ici hb

omit [Fintype I] [MeasurableSpace Ω] in
private theorem score_eq (n : ℕ) (hn : 0 < n) (ω : Ω) (i : I) :
    score X se n ω i = Real.sqrt n * approx X se θ n ω i := by
  have hp : Real.sqrt n ≠ 0 := by positivity
  simp only [score, approx, mul_comm (Real.sqrt n) (X n ω i - θ i),
    mul_inv_cancel_right₀ hp, sub_add_cancel, mul_div_assoc]

private theorem separate (h : Inputs μ ν X se θ σ Z) {j : I} {δ : ℝ}
    (hj : δ + δ < θ j / σ j) {n : ℕ} (hn : 0 < n) {ω : Ω}
    (hw : ‖approx X se θ n ω - (fun i => θ i / σ i)‖ < δ) :
    Real.sqrt n * δ < score X se n ω j ∧
      ∀ i, θ i ≤ 0 → score X se n ω i ≤ Real.sqrt n * δ := by
  have hb (i : I) : |approx X se θ n ω i - θ i / σ i| < δ := by
    rw [← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_le_pi_norm (approx X se θ n ω - (fun i => θ i / σ i)) i) hw
  constructor
  · rw [score_eq (θ := θ) n hn]
    exact mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hb j)).1]) (by positivity)
  intro i hi
  rw [score_eq (θ := θ) n hn]
  exact mul_le_mul_of_nonneg_left
    (by linarith [(abs_lt.mp (hb i)).2, div_nonpos_of_nonpos_of_nonneg hi (h.pos i).le])
    (Real.sqrt_nonneg _)


/-- Local fixed-alternative power result for HLN (2011), Theorem 4, p. 467.
Only one strictly positive population contrast is needed. -/
theorem power (h : Inputs μ ν X se θ σ Z) (ha : ∃ i, 0 < θ i) (c : ℝ) :
    Tendsto (fun n => μ.real (reject X se c n)) atTop (𝓝 1) := by
  obtain ⟨j,hj⟩ := ha
  let δ := θ j / σ j / 3
  have hp := div_pos hj (h.pos j)
  have hd : 0 < δ := by unfold δ; positivity
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (close h hd)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (measureReal_mono (subset_univ (reject X se c n))).trans_eq
      probReal_univ)
  have hr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hr.eventually (eventually_gt_atTop (c / δ))]
    with n hn hc
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (measureReal_union_le _ _)
  rw [← probReal_univ (μ := μ)]
  refine measureReal_mono ?_
  intro ω _
  by_cases hw : ‖approx X se θ n ω - (fun i => θ i / σ i)‖ < δ
  · exact Or.inl ⟨j, ((div_lt_iff₀ hd).mp hc).trans
      (separate h (j := j) (by unfold δ; linarith) hn hw).1⟩
  exact Or.inr (le_of_not_gt hw)

/-- Local probabilistic reading of the elimination conclusion in HLN (2011),
Theorem 4, p. 467. Any tie-breaking choice works, even in outer probability. -/
theorem elimination (h : Inputs μ ν X se θ σ Z) (ha : ∃ i, 0 < θ i)
    (pick : ℕ → Ω → I)
    (hmax : ∀ n ω i, score X se n ω i ≤ score X se n ω (pick n ω)) :
    Tendsto (fun n => μ.real {ω | θ (pick n ω) ≤ 0}) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := ha
  let δ := θ j / σ j / 3
  have hp := div_pos hj (h.pos j)
  have hd : 0 < δ := by unfold δ; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (close h hd)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measureReal_mono ?_
  intro ω hw
  change δ ≤ ‖approx X se θ n ω - (fun i => θ i / σ i)‖
  apply le_of_not_gt
  intro he
  obtain ⟨hl,hu⟩ := separate h (j := j) (δ := δ) (ω := ω) (by unfold δ; linarith) hn he
  exact hl.not_ge ((hmax n ω j).trans (hu _ hw))


/-- Local nonrejection bound for HLN (2011), Theorem 4, p. 467. -/
theorem miss (h : Inputs μ ν X se θ σ Z) (ha : ∃ i, 0 < θ i) (c : ℝ) :
    Tendsto (fun n => μ.real (reject X se c n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := ha
  let δ := θ j / σ j / 3
  have hp := div_pos hj (h.pos j)
  have hd : 0 < δ := by unfold δ; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (close h hd)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  have hr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hr.eventually (eventually_gt_atTop (c / δ))]
    with n hn hc
  refine measureReal_mono ?_
  intro ω hw
  change δ ≤ ‖approx X se θ n ω - (fun i => θ i / σ i)‖
  apply le_of_not_gt
  intro he
  exact hw ⟨j, ((div_lt_iff₀ hd).mp hc).trans
    (separate h (j := j) (δ := δ) (ω := ω) (by unfold δ; linarith) hn he).1⟩

end Econometrics.Inference.ModelComparison
