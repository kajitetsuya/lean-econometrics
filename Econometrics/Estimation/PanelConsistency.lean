module

public import Econometrics.Estimation.PanelWithin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.BigOperators.Fin

/-!
# Consistency of the balanced-panel within estimator

The independent draws are whole unit histories. Dependence among the observations
within each history is unrestricted. The two sample moments use the same normalization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix Topology

namespace Econometrics.Estimation.PanelWithin

variable {A T K : Type*} [Fintype T] [Fintype K] [DecidableEq K]

/-- The within Gram contribution of one unit history. -/
noncomputable def historyGram (X : A → T → K → ℝ) (a : A) : Matrix K K ℝ :=
  Matrix.of fun j k => ∑ t, within (fun s => X a s j) t * within (fun s => X a s k) t

/-- The within regressor–outcome cross-moment contribution of one unit history. -/
noncomputable def historyCross (X : A → T → K → ℝ) (Y : A → T → ℝ) (a : A) : K → ℝ :=
  fun j => ∑ t, within (fun s => X a s j) t * within (Y a) t

variable {Ω : Type*}

noncomputable def sampleWithinGram (X : A → T → K → ℝ) (history : ℕ → Ω → A)
    (n : ℕ) (ω : Ω) : Matrix K K ℝ :=
  Matrix.of fun j k => (∑ i ∈ Finset.range n, historyGram X (history i ω) j k) / n

noncomputable def sampleWithinCross (X : A → T → K → ℝ) (Y : A → T → ℝ)
    (history : ℕ → Ω → A) (n : ℕ) (ω : Ω) : K → ℝ :=
  fun j => (∑ i ∈ Finset.range n, historyCross X Y (history i ω) j) / n

/-- The within estimator solves the sample within normal equations at full sample rank. -/
noncomputable def withinCoefficient (X : A → T → K → ℝ) (Y : A → T → ℝ)
    (history : ℕ → Ω → A) (n : ℕ) (ω : Ω) : K → ℝ :=
  (sampleWithinGram X history n ω)⁻¹ *ᵥ sampleWithinCross X Y history n ω

theorem withinCoefficient_normal (X : A → T → K → ℝ) (Y : A → T → ℝ)
    (history : ℕ → Ω → A) (n : ℕ) (ω : Ω) (h : (sampleWithinGram X history n ω).det ≠ 0) :
    sampleWithinGram X history n ω *ᵥ withinCoefficient X Y history n ω =
      sampleWithinCross X Y history n ω := by
  rw [withinCoefficient, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]


/-- At positive sample size and nonsingular within Gram, the sample moment coefficient
is the least-squares coefficient of the stacked within-transformed panel. -/
theorem withinCoefficient_eq_leastSquares [DecidableEq T] [Nonempty T]
    (X : A → T → K → ℝ) (Y : A → T → ℝ) (history : ℕ → Ω → A)
    (n : ℕ) (ω : Ω) (hn : 0 < n) (h : (sampleWithinGram X history n ω).det ≠ 0) :
    withinCoefficient X Y history n ω =
      leastSquares (withinDesign (Matrix.of fun r : Fin n × T => X (history r.1 ω) r.2))
        (withinPanel (fun r : Fin n × T => Y (history r.1 ω) r.2)) := by
  let A₀ : Matrix (Fin n × T) K ℝ :=
    withinDesign (Matrix.of fun r : Fin n × T => X (history r.1 ω) r.2)
  let y₀ := withinPanel (fun r : Fin n × T => Y (history r.1 ω) r.2)
  let G := sampleWithinGram X history n ω
  let q := sampleWithinCross X Y history n ω
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hG : A₀ᵀ * A₀ = (n : ℝ) • G := by
    ext j k
    change (∑ r : Fin n × T,
      within (fun t => X (history r.1 ω) t j) r.2 *
        within (fun t => X (history r.1 ω) t k) r.2) =
      (n : ℝ) * ((∑ i ∈ Finset.range n, historyGram X (history i ω) j k) / n)
    rw [Fintype.sum_prod_type, mul_div_cancel₀ _ hnR]
    exact Fin.sum_univ_eq_sum_range (fun i => historyGram X (history i ω) j k) n
  have hq : A₀ᵀ *ᵥ y₀ = (n : ℝ) • q := by
    funext j
    change (∑ r : Fin n × T,
      within (fun t => X (history r.1 ω) t j) r.2 *
        within (Y (history r.1 ω)) r.2) =
      (n : ℝ) * ((∑ i ∈ Finset.range n, historyCross X Y (history i ω) j) / n)
    rw [Fintype.sum_prod_type, mul_div_cancel₀ _ hnR]
    exact Fin.sum_univ_eq_sum_range (fun i => historyCross X Y (history i ω) j) n
  have hinj : Function.Injective A₀.mulVec := by
    intro b c hbc
    have hh := congrArg (fun u => A₀ᵀ *ᵥ u) hbc
    simp only [Matrix.mulVec_mulVec, hG, Matrix.smul_mulVec] at hh
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr h))
    funext k
    exact mul_left_cancel₀ hnR (congrFun hh k)
  apply eq_leastSquares_of_residual_normal _ _ _ hinj
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hG, hq, Matrix.smul_mulVec,
    withinCoefficient_normal X Y history n ω h, sub_self]

variable [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def populationWithinGram (X : A → T → K → ℝ) (history : ℕ → Ω → A)
    (μ : Measure Ω) : Matrix K K ℝ :=
  Matrix.of fun j k => ∫ ω, historyGram X (history 0 ω) j k ∂μ

noncomputable def populationWithinCross (X : A → T → K → ℝ) (Y : A → T → ℝ)
    (history : ℕ → Ω → A) (μ : Measure Ω) : K → ℝ :=
  fun j => ∫ ω, historyCross X Y (history 0 ω) j ∂μ

section IID

variable [MeasurableSpace A]

omit [DecidableEq K] in
/-- Primitive i.i.d. sampling of unit histories and integrable within moment contributions
give almost sure convergence of the sample Gram and cross moment. -/
theorem sampleWithinMoments_tendsto_ae
    (X : A → T → K → ℝ) (Y : A → T → ℝ) (history : ℕ → Ω → A)
    (hindep : iIndepFun history μ) (hident : ∀ i, IdentDistrib (history i) (history 0) μ μ)
    (hg : ∀ j k, Measurable (fun a => historyGram X a j k))
    (hq : ∀ j, Measurable (fun a => historyCross X Y a j))
    (hintG : ∀ j k, Integrable (fun ω => historyGram X (history 0 ω) j k) μ)
    (hintQ : ∀ j, Integrable (fun ω => historyCross X Y (history 0 ω) j) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => sampleWithinGram X history n ω) atTop (𝓝 (populationWithinGram X history μ)) ∧
      Tendsto (fun n => sampleWithinCross X Y history n ω) atTop (𝓝 (populationWithinCross X Y history μ)) := by
  have hG : ∀ᵐ ω ∂μ, ∀ j k, Tendsto (fun n => sampleWithinGram X history n ω j k)
      atTop (𝓝 (populationWithinGram X history μ j k)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    exact strong_law_ae_real _ (hintG j k)
      (fun i l hil => (hindep.indepFun hil).comp (hg j k) (hg j k))
      (fun i => (hident i).comp (hg j k))
  have hQ : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => sampleWithinCross X Y history n ω j)
      atTop (𝓝 (populationWithinCross X Y history μ j)) := by
    refine ae_all_iff.2 fun j => ?_
    exact strong_law_ae_real _ (hintQ j)
      (fun i l hil => (hindep.indepFun hil).comp (hq j) (hq j))
      (fun i => (hident i).comp (hq j))
  filter_upwards [hG, hQ] with ω hωG hωQ
  exact ⟨tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 (hωG j), tendsto_pi_nhds.2 hωQ⟩

/-- A nonsingular population within Gram and a valid population normal equation identify
the limit of the actual within estimate. Sample rank is eventually full almost surely. -/
theorem withinCoefficient_tendsto_ae
    (X : A → T → K → ℝ) (Y : A → T → ℝ) (history : ℕ → Ω → A)
    (hindep : iIndepFun history μ) (hident : ∀ i, IdentDistrib (history i) (history 0) μ μ)
    (hg : ∀ j k, Measurable (fun a => historyGram X a j k))
    (hq : ∀ j, Measurable (fun a => historyCross X Y a j))
    (hintG : ∀ j k, Integrable (fun ω => historyGram X (history 0 ω) j k) μ)
    (hintQ : ∀ j, Integrable (fun ω => historyCross X Y (history 0 ω) j) μ)
    (β : K → ℝ) (hRank : (populationWithinGram X history μ).det ≠ 0)
    (hValid : populationWithinGram X history μ *ᵥ β = populationWithinCross X Y history μ) :
    ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, (sampleWithinGram X history n ω).det ≠ 0) ∧
      Tendsto (fun n => withinCoefficient X Y history n ω) atTop (𝓝 β) := by
  filter_upwards [sampleWithinMoments_tendsto_ae X Y history hindep hident hg hq hintG hintQ]
    with ω hω
  let G := populationWithinGram X history μ
  let q := populationWithinCross X Y history μ
  have hDet := (continuous_id.matrix_det.tendsto G).comp hω.1
  refine ⟨hDet.eventually_ne hRank, ?_⟩
  have hInv : ContinuousAt (Inv.inv : Matrix K K ℝ → Matrix K K ℝ) G := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hRank
  have hContinuous : Continuous (fun p : Matrix K K ℝ × (K → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hlim : G⁻¹ *ᵥ q = β := by
    change G⁻¹ *ᵥ populationWithinCross X Y history μ = _
    rw [← hValid]
    change G⁻¹ *ᵥ (G *ᵥ β) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRank), Matrix.one_mulVec]
  have ht := (hContinuous.tendsto (G⁻¹, q)).comp
    ((hInv.tendsto.comp hω.1).prodMk_nhds hω.2)
  rw [hlim] at ht
  exact ht

end IID

end Econometrics.Estimation.PanelWithin
