module

public import Econometrics.Estimation.LinearIV
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Local GMM expansion and distributional transfer

The derivative in the first-order condition and the secant derivative between the
estimate and the target can differ. Their common limit determines the linear loading.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Econometrics.Estimation.GMM

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- The weighted moment criterion. -/
def criterion (W : Matrix I I ℝ) (g : I → ℝ) : ℝ := g ⬝ᵥ (W *ᵥ g)

/-- The GMM normal matrix. -/
def normal (D : Matrix I K ℝ) (W : Matrix I I ℝ) : Matrix K K ℝ := Dᵀ * W * D

omit [DecidableEq I] in
/-- Full column rank and a positive definite weight give a nonsingular normal matrix. -/
theorem normal_det_ne_zero (D : Matrix I K ℝ) (W : Matrix I I ℝ)
    (hD : Function.Injective D.mulVec) (hW : W.PosDef) : (normal D W).det ≠ 0 := by
  have h : (normal D W).PosDef := by
    simpa only [normal, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.conjTranspose_mul_mul_same hD
  exact h.det_pos.ne'

/-- The moment loading, with the sign supplied by the estimating equation. -/
noncomputable def loading (D : Matrix I K ℝ) (W : Matrix I I ℝ) : Matrix K I ℝ :=
  (normal D W)⁻¹ * (Dᵀ * W)

omit [DecidableEq I] in
/-- All regular GMM loadings are left inverses of the derivative. -/
theorem loading_mul (D : Matrix I K ℝ) (W : Matrix I I ℝ)
    (h : (normal D W).det ≠ 0) : loading D W * D = 1 := by
  unfold loading
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (normal D W) (isUnit_iff_ne_zero.mpr h)

/-- For linear sample moments, the GMM coefficient is a linear function of the
sample outcome moments. -/
noncomputable def linearEstimate (D : Matrix I K ℝ) (W : Matrix I I ℝ) (y : I → ℝ) :
    K → ℝ := loading D W *ᵥ y

omit [DecidableEq I] in
/-- The exact score identity for a linear moment fit. -/
theorem linearEstimate_sub (D : Matrix I K ℝ) (W : Matrix I I ℝ) (y : I → ℝ)
    (β : K → ℝ) (h : (normal D W).det ≠ 0) :
    linearEstimate D W y - β = -(loading D W *ᵥ (D *ᵥ β - y)) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, loading_mul D W h, Matrix.one_mulVec, neg_sub]
  rfl

/-- The cross-moment form of 2SLS is linear GMM with the inverse instrument Gram weight. -/
theorem linearEstimate_inv_eq_twoStageLeastSquares (D : Matrix I K ℝ) (G : Matrix I I ℝ)
    (y : I → ℝ) : linearEstimate D G⁻¹ y = twoStageLeastSquares D G y := by
  simp only [linearEstimate, loading, normal, twoStageLeastSquares, ivLoading, ivNormal, Matrix.mul_assoc]

omit [DecidableEq I] in
/-- A regular linear fit satisfies the weighted sample normal equation exactly. -/
theorem linearEstimate_normal_eq (D : Matrix I K ℝ) (W : Matrix I I ℝ) (y : I → ℝ)
    (h : (normal D W).det ≠ 0) :
    (Dᵀ * W) *ᵥ (D *ᵥ linearEstimate D W y - y) = 0 := by
  have hmul : normal D W * loading D W = Dᵀ * W := by
    unfold loading
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  change (normal D W) *ᵥ (loading D W *ᵥ y) - (Dᵀ * W) *ᵥ y = 0
  rw [Matrix.mulVec_mulVec, hmul, sub_self]

omit [DecidableEq I] in
/-- Solving the local normal equation gives the coefficient error from the score
and an explicit first-order-condition residual. -/
theorem error_eq (D J : Matrix I K ℝ) (W : Matrix I I ℝ)
    (δ : K → ℝ) (g : I → ℝ) (h : (Dᵀ * W * J).det ≠ 0) :
    δ = (Dᵀ * W * J)⁻¹ *ᵥ (((Dᵀ * W) *ᵥ (g + J *ᵥ δ)) - (Dᵀ * W) *ᵥ g) := by
  rw [Matrix.mulVec_add, add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

local instance {m n : Type*} [Finite m] [Finite n] : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

set_option maxHeartbeats 350000 in
omit [DecidableEq I] in
/-- If the empirical secant and estimating-equation derivative converge to the same
regular population derivative, a score limit transfers to the GMM coefficient. The
scaled first-order-condition error is allowed to vanish in probability. -/
theorem tendstoInDistribution_score_and_error_of_secant
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (δ : ℕ → Ω → K → ℝ) (g : ℕ → Ω → I → ℝ)
    (Dₙ Jₙ : ℕ → Ω → Matrix I K ℝ) (Wₙ : ℕ → Ω → Matrix I I ℝ)
    (D : Matrix I K ℝ) (W : Matrix I I ℝ) (S : Ω' → I → ℝ)
    (hNormal : (normal D W).det ≠ 0)
    (hParams : TendstoInMeasure μ (fun n ω => (Dₙ n ω, Jₙ n ω, Wₙ n ω))
      atTop (fun _ => (D, D, W)))
    (hmParams : ∀ n, AEMeasurable (fun ω => (Dₙ n ω, Jₙ n ω, Wₙ n ω)) μ)
    (hδ : ∀ n, AEMeasurable (δ n) μ)
    (hScore : TendstoInDistribution g atTop S (fun _ => μ) ν)
    (hFOC : TendstoInMeasure μ
      (fun n ω => ((Dₙ n ω)ᵀ * Wₙ n ω) *ᵥ (g n ω + Jₙ n ω *ᵥ δ n ω))
      atTop (fun _ => 0)) :
    TendstoInDistribution (fun n ω => (g n ω, δ n ω)) atTop
      (fun ω => (S ω, -(loading D W *ᵥ S ω))) (fun _ => μ) ν := by
  let f (p : Matrix I K ℝ × Matrix I K ℝ × Matrix I I ℝ) : Matrix K I ℝ := p.1ᵀ * p.2.2
  let m (p : Matrix I K ℝ × Matrix I K ℝ × Matrix I I ℝ) : Matrix K K ℝ := f p * p.2.1
  let r (n : ℕ) (ω : Ω) : K → ℝ := f (Dₙ n ω, Jₙ n ω, Wₙ n ω) *ᵥ
    (g n ω + Jₙ n ω *ᵥ δ n ω)
  let p (n : ℕ) (ω : Ω) := (Dₙ n ω, Jₙ n ω, Wₙ n ω)
  let L (q : Matrix I K ℝ × Matrix I K ℝ × Matrix I I ℝ) :
      Matrix K K ℝ × Matrix K I ℝ := ((m q)⁻¹, (m q)⁻¹ * f q)
  have hf : Continuous f := by unfold f; fun_prop
  have hm : Continuous m := hf.matrix_mul (continuous_fst.comp continuous_snd)
  have hinv : ContinuousAt (fun q => (m q)⁻¹) (D, D, W) := by
    exact (continuousAt_inv_realMatrix (m (D, D, W)) hNormal).comp (f := m) hm.continuousAt
  have hmulLoad : Continuous (fun z : Matrix K K ℝ × Matrix K I ℝ => z.1 * z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hload : ContinuousAt L (D, D, W) :=
    hinv.prodMk (hmulLoad.continuousAt.comp (hinv.prodMk hf.continuousAt))
  have hmload : Measurable L := by
    have hi := measurable_inv_realMatrix.comp hm.measurable
    exact hi.prodMk ((continuous_fst.matrix_mul continuous_snd).measurable.comp (hi.prodMk hf.measurable))
  have hmr (n : ℕ) : AEMeasurable (r n) μ := by
    have hd : AEMeasurable (Jₙ n) μ := (hmParams n).snd.fst
    have hF : AEMeasurable (fun ω => f (p n ω)) μ :=
      hf.measurable.comp_aemeasurable (hmParams n)
    have hmul :
        Continuous (fun q : Matrix I K ℝ × (K → ℝ) => q.1 *ᵥ q.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hlocal := (hScore.forall_aemeasurable n).add
      (hmul.measurable.comp_aemeasurable (hd.prodMk (hδ n)))
    exact (continuous_fst.matrix_mulVec continuous_snd).measurable.comp_aemeasurable
      (hF.prodMk hlocal)
  have hpair := hScore.prodMk_of_tendstoInMeasure_const g r S hFOC hmr
  let fit (n : ℕ) (ω : Ω) := (L (p n ω)).1 *ᵥ (r n ω) - (L (p n ω)).2 *ᵥ (g n ω)
  let toEntries (z : Matrix K K ℝ × Matrix K I ℝ) :
      (K → K → ℝ) × (K → I → ℝ) := (Matrix.of.symm z.1, Matrix.of.symm z.2)
  have hEntries : Continuous toEntries := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_fst : Continuous (fun z : Matrix K K ℝ × Matrix K I ℝ => z.1)).matrix_elem i j
    · exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_snd : Continuous (fun z : Matrix K K ℝ × Matrix K I ℝ => z.2)).matrix_elem i j
  have hParam : TendstoInMeasure μ p atTop (fun _ => (D, D, W)) := hParams
  have hEntryLoad : ContinuousAt (toEntries ∘ L) (D, D, W) :=
    (hEntries.continuousAt (x := L (D, D, W))).comp (f := L) hload
  have hmEntries : Measurable toEntries :=
    ((Matrix.ofMeasurableEquiv K K ℝ).symm.measurable.comp measurable_fst).prodMk
      ((Matrix.ofMeasurableEquiv K I ℝ).symm.measurable.comp measurable_snd)
  let transform (z : ((I → ℝ) × (K → ℝ)) × ((K → K → ℝ) × (K → I → ℝ))) :=
    (z.1.1, Matrix.of z.2.1 *ᵥ z.1.2 - Matrix.of z.2.2 *ᵥ z.1.1)
  have htrans : Continuous transform := by
    unfold transform
    fun_prop
  have hfit : TendstoInDistribution (fun n ω => (g n ω, fit n ω)) atTop
      (fun ω => (S ω, -(loading D W *ᵥ S ω))) (fun _ => μ) ν := by
    have htEntries : TendstoInMeasure μ (fun n ω => toEntries (L (p n ω))) atTop
        (fun _ => toEntries (L (D, D, W))) :=
      tendstoInMeasure_continuousAt_const (f := toEntries ∘ L) hParam hEntryLoad
    have hme (n : ℕ) : AEMeasurable (fun ω => toEntries (L (p n ω))) μ :=
      (hmEntries.comp hmload).comp_aemeasurable (hmParams n)
    have ht := hpair.continuous_comp_prodMk_of_tendstoInMeasure_const htrans htEntries hme
    simp only [transform, toEntries, Equiv.apply_symm_apply] at ht
    change TendstoInDistribution (fun n ω => (g n ω, fit n ω)) atTop
      (fun ω => (S ω, ((normal D W)⁻¹ : Matrix K K ℝ) *ᵥ 0 - loading D W *ᵥ S ω))
      (fun _ => μ) ν at ht
    simpa only [Matrix.mulVec_zero, zero_sub] using ht
  refine tendstoInDistribution_of_tendstoInMeasure_sub (fun n ω => (g n ω, δ n ω))
    (fun ω => (S ω, -(loading D W *ᵥ S ω))) hfit ?_
    (fun n => (hScore.forall_aemeasurable n).prodMk (hδ n))
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hGood : {q | (m q).det ≠ 0} ∈ 𝓝 (D, D, W) :=
    ((continuous_id.matrix_det.comp hm).continuousAt.tendsto).eventually_ne hNormal
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hGood
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hParams a ha) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hbad
  change a ≤ dist (p n ω) (D, D, W)
  by_contra! hclose
  have hn : (m (p n ω)).det ≠ 0 := hball hclose
  have heq : δ n ω = fit n ω := by
    change δ n ω = (m (p n ω))⁻¹ *ᵥ r n ω -
      ((m (p n ω))⁻¹ * f (p n ω)) *ᵥ g n ω
    have he := error_eq (Dₙ n ω) (Jₙ n ω) (Wₙ n ω) (δ n ω) (g n ω) hn
    change δ n ω = (m (p n ω))⁻¹ *ᵥ (r n ω - f (p n ω) *ᵥ g n ω) at he
    unfold r
    simpa only [r, Matrix.mulVec_sub, Matrix.mulVec_mulVec] using he
  simp [heq, not_le_of_gt hε] at hbad

omit [DecidableEq I] in
/-- Sample-moment version of the GMM expansion. The approximate first-order
condition is imposed on the moment evaluated at the fitted parameter. -/
theorem tendstoInDistribution_gmm
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (estimate : ℕ → Ω → K → ℝ) (β : K → ℝ) (scale : ℕ → ℝ)
    (moment : ℕ → Ω → (K → ℝ) → I → ℝ)
    (Dₙ Jₙ : ℕ → Ω → Matrix I K ℝ) (Wₙ : ℕ → Ω → Matrix I I ℝ)
    (D : Matrix I K ℝ) (W : Matrix I I ℝ) (S : Ω' → I → ℝ)
    (hNormal : (normal D W).det ≠ 0)
    (hParams : TendstoInMeasure μ (fun n ω => (Dₙ n ω, Jₙ n ω, Wₙ n ω))
      atTop (fun _ => (D, D, W)))
    (hmParams : ∀ n, AEMeasurable (fun ω => (Dₙ n ω, Jₙ n ω, Wₙ n ω)) μ)
    (hMeas : ∀ n, AEMeasurable (estimate n) μ)
    (hSecant : ∀ n ω, moment n ω (estimate n ω) =
      moment n ω β + Jₙ n ω *ᵥ (estimate n ω - β))
    (hScore : TendstoInDistribution (fun n ω => scale n • moment n ω β)
      atTop S (fun _ => μ) ν)
    (hFOC : TendstoInMeasure μ
      (fun n ω => scale n • (((Dₙ n ω)ᵀ * Wₙ n ω) *ᵥ moment n ω (estimate n ω)))
      atTop (fun _ => 0)) :
    TendstoInDistribution (fun n ω => (scale n • moment n ω β,
      scale n • (estimate n ω - β))) atTop (fun ω => (S ω, -(loading D W *ᵥ S ω)))
      (fun _ => μ) ν := by
  have hm (n : ℕ) : AEMeasurable (fun ω => scale n • (estimate n ω - β)) μ := by
    let f (x : K → ℝ) := scale n • (x - β)
    have hf : Continuous f := by unfold f; fun_prop
    exact hf.measurable.comp_aemeasurable (hMeas n)
  refine tendstoInDistribution_score_and_error_of_secant
    (fun n ω => scale n • (estimate n ω - β)) _ Dₙ Jₙ Wₙ D W S hNormal
    hParams hmParams hm hScore ?_
  simpa only [hSecant, Matrix.mulVec_smul, ← smul_add] using hFOC

end Econometrics.Estimation.GMM
