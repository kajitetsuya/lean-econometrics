import Econometrics.Inference.ModelCalibration
import Econometrics.Statistics.Testing.PredictiveAccuracy
import Econometrics.Statistics.Testing.Elimination
import Mathlib.Tactic.FunProp

/-! Two forecasts in the equal-loss case of Hansen, Lunde and Nason (2011),
Theorem 1(i), p. 459, and the range test, pp. 465–466. This local example uses
Bartlett studentization and normal critical values, without resampling. -/

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open scoped Topology ProbabilityTheory Classical

namespace Walkthrough.ForecastComparison

/-- Select forecast zero when its sample loss is weakly worse, and forecast one
otherwise. Respect membership on singleton inputs. -/
noncomputable def pick (d : ℝ) (S : Finset Bool) : Bool :=
  let i := if 0 ≤ d then false else true
  if i ∈ S then i else !i

theorem pick_mem (d : ℝ) (S : Finset Bool) (h : S.Nonempty) : pick d S ∈ S := by
  obtain ⟨i, hi⟩ := h
  by_cases hsign : 0 ≤ d
  · by_cases hf : false ∈ S
    · simp [pick, hsign, hf]
    · cases i
      · exact (hf hi).elim
      · simp [pick, hsign, hf, hi]
  · by_cases ht : true ∈ S
    · simp [pick, hsign, ht]
    · cases i
      · simp [pick, hsign, ht, hi]
      · exact (ht hi).elim

/-- With two tied models, the first rejection already loses full coverage. -/
theorem both_survive (d : ℝ) (R : Prop) :
    Finset.univ ⊆ MCS.survivors (fun _ => R) (pick d) (pick_mem d) Finset.univ ↔ ¬R := by
  rw [MCS.survivors_step]
  split
  · rename_i h
    refine ⟨fun hs => ?_, fun hn => (hn h.2).elim⟩
    have hm := (MCS.survivors_subset _ _ (pick_mem d) _)
      (hs (Finset.mem_univ (pick d Finset.univ)))
    exact (Finset.notMem_erase _ _ hm).elim
  · rename_i h
    exact ⟨fun _ hr => h ⟨by simp, hr⟩, fun _ => Finset.Subset.refl _⟩

/-- Two tied models under an assumed conditional approximation to the null law.
The selector may use the same data as the test and its random cutoff. -/
theorem bootstrap_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (d : ℕ → Ω → ℝ) {G : ℕ → Ω → ℝ → ℝ} {q T : ℕ → Ω → ℝ} {c p : ℝ}
    (hT : TendstoInDistribution T atTop id (fun _ => μ) ν)
    (hG : ∀ x, x ≠ c → TendstoInMeasure μ (fun n ω => G n ω x) atTop
      (fun _ => ν.real (Set.Iic x)))
    (hq : ∀ n, ∀ᵐ ω ∂μ, ∀ x, q n ω ≤ x ↔ p ≤ G n ω x)
    (hm : ∀ n, AEMeasurable (q n) μ)
    (hl : ∀ x < c, ν.real (Set.Iic x) < p) (hr : ∀ x > c, p < ν.real (Set.Iic x))
    (hc : ν.real (Set.Iic c) = p) (hzero : ν {c} = 0) :
    Tendsto (fun n => μ.real {ω | Finset.univ ⊆ MCS.survivors
      (fun _ => q n ω < T n ω) (pick (d n ω)) (pick_mem _) Finset.univ}) atTop (𝓝 p) := by
  have ht := MCS.tendsto_bootstrapReject hT hG hq hm hl hr hc hzero
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_sub_cancel] at hu
  refine hu.congr fun n => ?_
  have he : {ω | Finset.univ ⊆ MCS.survivors
      (fun _ => q n ω < T n ω) (pick (d n ω)) (pick_mem _) Finset.univ} =
      {ω | q n ω < T n ω}ᶜ := by
    ext ω
    exact both_survive _ _
  have hmR : NullMeasurableSet {ω | q n ω < T n ω} μ := by
    rw [show {ω | q n ω < T n ω} = {ω | 0 < T n ω - q n ω} by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_pos]]
    exact ((hT.forall_aemeasurable n).sub (hm n)).nullMeasurable (measurableSet_Ioi (a := 0))
  rw [he, measureReal_compl₀ hmR, probReal_univ]

/-- Local MA(1) specialization with the Bartlett estimator computed on observed
loss differences. Both models minimize expected loss at every time, and the
probability that elimination retains both tends to the nominal coverage. -/
theorem movingAverage_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (innovation : ℕ → Ω → ℝ) (hindep : iIndepFun innovation μ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 4 μ) (centered : (∫ ω, innovation 0 ω ∂μ) = 0)
    (hv : 0 < Var[innovation 0; μ]) (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (hRate : Tendsto (fun n => (B n : ℝ) / Real.sqrt n) atTop (𝓝 0))
    {c α : ℝ} (hc : CalibratedNormalCutoff c α) :
    let first := constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 0
    let second := constantForecastSquaredLoss (movingAverageForecastOutcome innovation) 1
    let score := lossDifferential first second
    let lrv := fun k => bartlettLRV score k (B k)
    EqualExpectedLoss μ first second ∧
    Tendsto (fun n => μ.real {ω | Finset.univ ⊆ MCS.survivors
      (fun _ => ω ∈ predictiveAccuracyReject first second lrv c n)
      (pick (scoreSampleMean score n ω)) (pick_mem _) Finset.univ}) atTop (𝓝 (1 - α)) := by
  intro first second score lrv
  refine ⟨equalExpectedLoss_movingAverageForecast innovation hident
    (hLp.mono_exponent (by norm_num)) centered, ?_⟩
  have ht := tendsto_predictiveAccuracyReject_bartlettMovingAverage innovation hindep hident
    hLp centered hv B hB hRate hc
  refine (tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht).congr fun n => ?_
  have he : {ω | Finset.univ ⊆ MCS.survivors
      (fun _ => ω ∈ predictiveAccuracyReject first second lrv c n)
      (pick (scoreSampleMean score n ω)) (pick_mem _) Finset.univ} =
      (predictiveAccuracyReject first second lrv c n)ᶜ := by
    ext ω
    exact both_survive _ _
  rw [he, measureReal_compl₀, probReal_univ]
  have hs (t : ℕ) : AEMeasurable (score t) μ := by
    unfold score first second
    rw [lossDifferential_movingAverageForecast]
    exact (((hident t).aemeasurable_fst.add (hident (t + 1)).aemeasurable_fst).const_mul _)
  have hm : AEMeasurable (scoreSampleMean score n) μ := by
    unfold scoreSampleMean
    exact (Finset.aemeasurable_fun_sum _ (fun k _ => hs k)).div_const _
  have hvn : AEMeasurable (lrv n) μ := aemeasurable_bartlettLRV score hs _ _
  have hstat : AEMeasurable (fun ω =>
      Real.sqrt n * scoreSampleMean score n ω / Real.sqrt (lrv n ω)) μ :=
    (hm.const_mul (Real.sqrt n)).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable hvn)
  exact (continuous_abs.measurable.comp_aemeasurable hstat).nullMeasurable
      (measurableSet_Ioi (a := c))

end Walkthrough.ForecastComparison
