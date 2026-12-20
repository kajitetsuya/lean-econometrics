module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Mathlib.Probability.Distributions.Bernoulli
public import Econometrics.Estimation.LinearIV
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An i.i.d. scalar IV model

The no-intercept equation has instrument Z = 1, regressor X = 2 + S, and error u = S.
The centered disturbance S has variance one. The instrument's population moment is two.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace Econometrics.Estimation

noncomputable section

def scalarIVMean {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, S k ω) / n

def scalarIVError {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  scalarIVMean S n ω / (2 + scalarIVMean S n ω)

/-- The empirical second moment of the residual instrument score, expanded into moments. -/
def scalarIVResidualVariance {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let e := scalarIVError S n ω
  (1 - e) ^ 2 * scalarIVMean (fun k ω => S k ω ^ 2) n ω -
    4 * e * (1 - e) * scalarIVMean S n ω + 4 * e ^ 2

/-- Fitted coefficient using the constant instrument in a no-intercept regression. -/
def scalarIVFit {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  scalarIVMean Y n ω / scalarIVMean X n ω

/-- The scalar fitted coefficient is the one-instrument, one-regressor 2SLS coefficient. -/
theorem scalarIVFit_eq_twoStageLeastSquares {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (h : scalarIVMean X n ω ≠ 0) :
    scalarIVFit X Y n ω =
      twoStageLeastSquares (Matrix.of (fun _ _ : Fin 1 => scalarIVMean X n ω))
        1 (fun _ => scalarIVMean Y n ω) 0 :=
  (twoStageLeastSquares_fin1 _ _ h).symm

/-- The fitted residual instrument-score second moment, computed from observed data. -/
def scalarIVFittedVariance {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  scalarIVMean (fun k ω => (Y k ω - scalarIVFit X Y n ω * X k ω) ^ 2) n ω

/-- The interval is given by bounds on the centered, fitted-score-normalized coefficient. -/
def scalarIVConfidenceInterval {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (c : ℝ) : Set ℝ :=
  {b | Real.sqrt n * (scalarIVFit X Y n ω - b) * scalarIVMean X n ω /
    Real.sqrt (scalarIVFittedVariance X Y n ω) ∈ Set.Icc (-c) c}

/-- With positive fitted scaling, the acceptance set is an ordinary closed interval. -/
theorem scalarIVConfidenceInterval_eq_Icc {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (c : ℝ)
    (hr : 0 < Real.sqrt n * scalarIVMean X n ω /
      Real.sqrt (scalarIVFittedVariance X Y n ω)) :
    scalarIVConfidenceInterval X Y n ω c =
      Set.Icc (scalarIVFit X Y n ω - c /
        (Real.sqrt n * scalarIVMean X n ω / Real.sqrt (scalarIVFittedVariance X Y n ω)))
      (scalarIVFit X Y n ω + c /
        (Real.sqrt n * scalarIVMean X n ω / Real.sqrt (scalarIVFittedVariance X Y n ω))) := by
  ext b
  let r := Real.sqrt n * scalarIVMean X n ω / Real.sqrt (scalarIVFittedVariance X Y n ω)
  change 0 < r at hr
  have he : Real.sqrt n * (scalarIVFit X Y n ω - b) * scalarIVMean X n ω /
      Real.sqrt (scalarIVFittedVariance X Y n ω) = (scalarIVFit X Y n ω - b) * r := by
    dsimp [r]
    ring
  change (-c ≤ _ ∧ _ ≤ c) ↔
    scalarIVFit X Y n ω - c / r ≤ b ∧ b ≤ scalarIVFit X Y n ω + c / r
  rw [he]
  have hleft : scalarIVFit X Y n ω - c / r ≤ b ↔
      (scalarIVFit X Y n ω - b) * r ≤ c := by
    calc
      _ ↔ scalarIVFit X Y n ω - b ≤ c / r := by constructor <;> intro h <;> linarith
      _ ↔ _ := le_div_iff₀ hr
  have hright : b ≤ scalarIVFit X Y n ω + c / r ↔
      (b - scalarIVFit X Y n ω) * r ≤ c := by
    calc
      _ ↔ b - scalarIVFit X Y n ω ≤ c / r := by constructor <;> intro h <;> linarith
      _ ↔ _ := le_div_iff₀ hr
  rw [hleft, hright]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]

/-- In the worked model, the sample moment ratio has the stated coefficient error. -/
theorem scalarIVFit_model {Ω : Type*} (S : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) (hdenom : 2 + scalarIVMean S n ω ≠ 0) :
    scalarIVFit (fun k ω => 2 + S k ω) (fun k ω => β * (2 + S k ω) + S k ω) n ω =
      β + scalarIVError S n ω := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hX : scalarIVMean (fun k ω => 2 + S k ω) n ω = 2 + scalarIVMean S n ω := by
    unfold scalarIVMean
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hY : scalarIVMean (fun k ω => β * (2 + S k ω) + S k ω) n ω =
      β * scalarIVMean (fun k ω => 2 + S k ω) n ω + scalarIVMean S n ω := by
    unfold scalarIVMean
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold scalarIVFit
  rw [hY, hX]
  unfold scalarIVError
  field_simp

/-- The expanded residual formula equals its empirical second moment at positive sample sizes. -/
theorem scalarIVResidualVariance_eq_sum {Ω : Type*} (S : ℕ → Ω → ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    scalarIVResidualVariance S n ω =
      (∑ k ∈ Finset.range n, (S k ω - scalarIVError S n ω * (2 + S k ω)) ^ 2) / n := by
  let e := scalarIVError S n ω
  have hexpand :
      (∑ k ∈ Finset.range n, (S k ω - e * (2 + S k ω)) ^ 2) =
        (1-e)^2 * (∑ k ∈ Finset.range n, S k ω ^ 2) -
          4*e*(1-e)*(∑ k ∈ Finset.range n, S k ω) + (n : ℝ)* (4*e^2) := by
    calc
      _ = ∑ k ∈ Finset.range n, ((1-e)^2 * S k ω ^ 2 -
          4*e*(1-e)*S k ω + 4*e^2) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  change _ = (∑ k ∈ Finset.range n, (S k ω - e * (2 + S k ω)) ^ 2) / (n : ℝ)
  rw [hexpand]
  unfold scalarIVResidualVariance scalarIVMean
  change (1-e)^2 * ((∑ k ∈ Finset.range n, S k ω ^ 2) / n) -
    4*e*(1-e)*((∑ k ∈ Finset.range n, S k ω) / n) + 4*e^2 = _
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- Fitted residuals in the model are computable from the observed regressor and response. -/
theorem scalarIVFittedVariance_model {Ω : Type*} (S : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) (hdenom : 2 + scalarIVMean S n ω ≠ 0) :
    scalarIVFittedVariance (fun k ω => 2 + S k ω)
      (fun k ω => β * (2 + S k ω) + S k ω) n ω = scalarIVResidualVariance S n ω := by
  unfold scalarIVFittedVariance scalarIVMean
  dsimp only
  rw [scalarIVFit_model S β n hn ω hdenom, scalarIVResidualVariance_eq_sum S n hn ω]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-- A regressor bounded below by one has a positive sample mean at every positive size. -/
theorem scalarIVMean_regressor_pos {Ω : Type*} (S : ℕ → Ω → ℝ)
    (hbound : ∀ k ω, -1 ≤ S k ω) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    0 < 2 + scalarIVMean S n ω := by
  have hsum : -(n : ℝ) ≤ ∑ k ∈ Finset.range n, S k ω := by
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun k _ => hbound k ω)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm : -1 ≤ scalarIVMean S n ω := by
    unfold scalarIVMean
    apply (le_div_iff₀ hnR).mpr
    simpa using hsum
  linarith

/-- The observed-data interval event equals the studentized score event in this model. -/
theorem mem_scalarIVConfidenceInterval_model {Ω : Type*} (S : ℕ → Ω → ℝ) (β c : ℝ)
    (n : ℕ) (hn : 0 < n) (ω : Ω) (hdenom : 2 + scalarIVMean S n ω ≠ 0) :
    β ∈ scalarIVConfidenceInterval (fun k ω => 2 + S k ω)
      (fun k ω => β * (2 + S k ω) + S k ω) n ω c ↔
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, S k ω) *
        (Real.sqrt (scalarIVResidualVariance S n ω))⁻¹ ∈ Set.Icc (-c) c := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsqrt : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hX : scalarIVMean (fun k ω => 2 + S k ω) n ω = 2 + scalarIVMean S n ω := by
    unfold scalarIVMean
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  change _ ∈ Set.Icc (-c) c ↔ _
  rw [scalarIVFit_model S β n (Nat.ne_of_gt hn) ω hdenom,
    scalarIVFittedVariance_model S β n (Nat.ne_of_gt hn) ω hdenom, hX]
  have he : Real.sqrt n * (β + scalarIVError S n ω - β) *
        (2 + scalarIVMean S n ω) =
      (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, S k ω := by
    unfold scalarIVError
    have hcancel : scalarIVMean S n ω / (2 + scalarIVMean S n ω) *
        (2 + scalarIVMean S n ω) = scalarIVMean S n ω := div_mul_cancel₀ _ hdenom
    calc
      _ = Real.sqrt n * scalarIVMean S n ω := by
        rw [add_sub_cancel_left, mul_assoc, hcancel]
      _ = _ := by
        unfold scalarIVMean
        field_simp
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
  rw [he, div_eq_mul_inv]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Measurable observations give a measurable interval coverage event. -/
theorem measurableSet_scalarIVConfidenceInterval (X Y : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (n : ℕ) (β c : ℝ) :
    MeasurableSet {ω | β ∈ scalarIVConfidenceInterval X Y n ω c} := by
  have hmX : Measurable (scalarIVMean X n) :=
    (Finset.measurable_fun_sum _ (fun k _ => hX k)).div_const _
  have hmY : Measurable (scalarIVMean Y n) :=
    (Finset.measurable_fun_sum _ (fun k _ => hY k)).div_const _
  have hfit : Measurable (scalarIVFit X Y n) := hmY.div hmX
  have hvar : Measurable (scalarIVFittedVariance X Y n) := by
    unfold scalarIVFittedVariance scalarIVMean
    fun_prop
  have hstat : Measurable (fun ω => Real.sqrt n * (scalarIVFit X Y n ω - β) *
      scalarIVMean X n ω / Real.sqrt (scalarIVFittedVariance X Y n ω)) := by fun_prop
  exact hstat measurableSet_Icc

/-- The constant instrument is valid and relevant, while the regressor is endogenous. -/
theorem scalarIV_population_moments (S : Ω → ℝ) (hint : Integrable S μ)
    (hint2 : Integrable (fun ω => S ω ^ 2) μ)
    (hcenter : ∫ ω, S ω ∂μ = 0) (hsecond : ∫ ω, S ω ^ 2 ∂μ = 1) (β : ℝ) :
    (∫ ω, 2 + S ω ∂μ) = 2 ∧
      (∫ ω, (2 + S ω) * S ω ∂μ) = 1 ∧
      (∫ ω, β * (2 + S ω) + S ω ∂μ) = β * 2 := by
  have hX : (∫ ω, 2 + S ω ∂μ) = 2 := by
    rw [integral_add (integrable_const _) hint, hcenter]
    simp
  refine ⟨hX, ?_, ?_⟩
  · have he : (fun ω => (2 + S ω) * S ω) = (fun ω => 2 * S ω + S ω ^ 2) := by
      funext ω
      ring
    rw [he, integral_add (hint.const_mul 2) hint2, integral_const_mul, hcenter, hsecond]
    norm_num
  · have hXi := (integrable_const (2 : ℝ)).add hint
    change Integrable (fun ω => 2 + S ω) μ at hXi
    rw [integral_add (hXi.const_mul β) hint,
      integral_const_mul, hX, hcenter, add_zero]

omit [IsProbabilityMeasure μ] in
/-- The sample disturbance mean converges to zero under primitive i.i.d. assumptions. -/
theorem scalarIVMean_tendsto_ae (S : ℕ → Ω → ℝ) (hint : Integrable (S 0) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scalarIVMean S n ω) atTop (𝓝 0) := by
  simpa only [scalarIVMean, hcenter] using
    strong_law_ae_real S hint (fun _ _ hij => hindep.indepFun hij) hident

omit [IsProbabilityMeasure μ] in
/-- The reciprocal sample moment converges to one half. -/
theorem scalarIVLoading_tendsto_ae (S : ℕ → Ω → ℝ) (hint : Integrable (S 0) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (2 + scalarIVMean S n ω)⁻¹) atTop (𝓝 (1 / 2)) := by
  filter_upwards [scalarIVMean_tendsto_ae S hint hindep hident hcenter] with ω hω
  have ht := (tendsto_const_nhds.add hω).inv₀ (by norm_num : (2 : ℝ) + 0 ≠ 0)
  norm_num at ht ⊢
  exact ht

omit [IsProbabilityMeasure μ] in
/-- The estimated coefficient error vanishes almost surely. -/
theorem scalarIVError_tendsto_ae (S : ℕ → Ω → ℝ) (hint : Integrable (S 0) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scalarIVError S n ω) atTop (𝓝 0) := by
  filter_upwards [scalarIVMean_tendsto_ae S hint hindep hident hcenter,
    scalarIVLoading_tendsto_ae S hint hindep hident hcenter] with ω hm hl
  simpa only [scalarIVError, div_eq_mul_inv, zero_mul] using hm.mul hl

omit [IsProbabilityMeasure μ] in
/-- The residual score variance estimate converges to one under finite second moments. -/
theorem scalarIVResidualVariance_tendsto_ae (S : ℕ → Ω → ℝ)
    (hint : Integrable (S 0) μ) (hint2 : Integrable (fun ω => S 0 ω ^ 2) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scalarIVResidualVariance S n ω) atTop (𝓝 1) := by
  have hi2 : iIndepFun (fun k ω => S k ω ^ 2) μ :=
    hindep.comp (fun _ x => x ^ 2) (by fun_prop)
  have hd2 : ∀ k, IdentDistrib (fun ω => S k ω ^ 2) (fun ω => S 0 ω ^ 2) μ μ :=
    fun k => (hident k).comp (by fun_prop : Measurable (fun x : ℝ => x ^ 2))
  have hq := strong_law_ae_real (fun k ω => S k ω ^ 2) hint2
    (fun _ _ hij => hi2.indepFun hij) hd2
  rw [hsecond] at hq
  filter_upwards [scalarIVMean_tendsto_ae S hint hindep hident hcenter,
    scalarIVError_tendsto_ae S hint hindep hident hcenter, hq] with ω hm he hq
  change Tendsto (fun n => scalarIVMean (fun k ω => S k ω ^ 2) n ω) atTop (𝓝 1) at hq
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h4 : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
  have hv := (((h1.sub he).pow 2).mul hq).sub
    (((h4.mul he).mul (h1.sub he)).mul hm)
  have ht := hv.add (h4.mul (he.pow 2))
  norm_num at ht
  exact ht

omit [IsProbabilityMeasure μ] in
/-- Consistency of the observed-data coefficient estimate in the worked model. -/
theorem scalarIVFit_consistent (S : ℕ → Ω → ℝ) (β : ℝ) (hint : Integrable (S 0) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hbound : ∀ k ω, -1 ≤ S k ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scalarIVFit (fun k ω => 2 + S k ω)
      (fun k ω => β * (2 + S k ω) + S k ω) n ω) atTop (𝓝 β) := by
  filter_upwards [scalarIVError_tendsto_ae S hint hindep hident hcenter] with ω hω
  have ht : Tendsto (fun n => β + scalarIVError S n ω) atTop (𝓝 β) := by
    simpa only [add_zero] using tendsto_const_nhds.add hω
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scalarIVFit_model S β n (Nat.ne_of_gt hn) ω
    (ne_of_gt (scalarIVMean_regressor_pos S hbound n hn ω))).symm

omit [IsProbabilityMeasure μ] in
/-- Consistency of the fitted score variance computed from observed data. -/
theorem scalarIVFittedVariance_consistent (S : ℕ → Ω → ℝ) (β : ℝ)
    (hint : Integrable (S 0) μ) (hint2 : Integrable (fun ω => S 0 ω ^ 2) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1)
    (hbound : ∀ k ω, -1 ≤ S k ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scalarIVFittedVariance (fun k ω => 2 + S k ω)
      (fun k ω => β * (2 + S k ω) + S k ω) n ω) atTop (𝓝 1) := by
  filter_upwards [scalarIVResidualVariance_tendsto_ae S hint hint2 hindep hident hcenter hsecond]
    with ω hω
  apply hω.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scalarIVFittedVariance_model S β n (Nat.ne_of_gt hn) ω
    (ne_of_gt (scalarIVMean_regressor_pos S hbound n hn ω))).symm

/-- A primitive disturbance CLT yields the scalar IV limit, with loading one half. -/
theorem scalarIVError_tendstoInDistribution
    (S : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hint : Integrable (S 0) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, S k ω) *
        (2 + scalarIVMean S n ω)⁻¹)
      atTop (fun ω => Z ω * (1 / 2)) (fun _ => μ) ν := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hZ hcenter hsecond hindep hident
  have hm (n : ℕ) : AEMeasurable (fun ω => (2 + scalarIVMean S n ω)⁻¹) μ := by
    unfold scalarIVMean
    have hs (k : ℕ) := (hident k).aemeasurable_fst
    fun_prop
  have hp := tendstoInMeasure_of_tendsto_ae
    (fun n => (hm n).aestronglyMeasurable)
    (scalarIVLoading_tendsto_ae S hint hindep hident hcenter)
  exact hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hp hm

/-- A feasible residual-score normalization has a standard normal limit. -/
theorem scalarIVStudentized_tendstoInDistribution
    (S : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hint : Integrable (S 0) μ)
    (hint2 : Integrable (fun ω => S 0 ω ^ 2) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, S k ω) *
        (Real.sqrt (scalarIVResidualVariance S n ω))⁻¹)
      atTop Z (fun _ => μ) ν := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hZ hcenter hsecond hindep hident
  have hv := scalarIVResidualVariance_tendsto_ae S hint hint2 hindep hident hcenter hsecond
  have hl : ∀ᵐ ω ∂μ, Tendsto
      (fun n => (Real.sqrt (scalarIVResidualVariance S n ω))⁻¹) atTop (𝓝 1) := by
    filter_upwards [hv] with ω hω
    simpa using (hω.sqrt).inv₀ (by norm_num : Real.sqrt 1 ≠ 0)
  have hm (n : ℕ) : AEMeasurable
      (fun ω => (Real.sqrt (scalarIVResidualVariance S n ω))⁻¹) μ := by
    have hs (k : ℕ) := (hident k).aemeasurable_fst
    have hmean : AEMeasurable (scalarIVMean S n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun k _ => hs k)).div_const _
    have hsq : AEMeasurable (scalarIVMean (fun k ω => S k ω ^ 2) n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun k _ => (hs k).pow_const 2)).div_const _
    have he : AEMeasurable (scalarIVError S n) μ := by
      unfold scalarIVError
      fun_prop
    dsimp only [scalarIVResidualVariance]
    fun_prop
  have hp := tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) hl
  have ht := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hp hm
  simpa only [mul_one] using ht

/-- A fixed normal cutoff gives the corresponding limiting pointwise coverage. -/
theorem scalarIVStudentized_coverage
    (S : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hint : Integrable (S 0) μ)
    (hint2 : Integrable (fun ω => S 0 ω ^ 2) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun (n : ℕ) => μ.real {ω |
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, S k ω) *
        (Real.sqrt (scalarIVResidualVariance S n ω))⁻¹ ∈ Set.Icc (-c) c})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) :=
  Statistics.tendsto_measureReal_gaussian_interval
    (scalarIVStudentized_tendstoInDistribution S Z hint hint2 hindep hident hcenter hsecond hZ)
    hZ c hc

/-- The data-only interval has limiting pointwise coverage at a fixed normal cutoff. -/
theorem scalarIVConfidenceInterval_coverage
    (S : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (β : ℝ) (hint : Integrable (S 0) μ)
    (hint2 : Integrable (fun ω => S 0 ω ^ 2) μ)
    (hindep : iIndepFun S μ) (hident : ∀ i, IdentDistrib (S i) (S 0) μ μ)
    (hcenter : ∫ ω, S 0 ω ∂μ = 0) (hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1)
    (hbound : ∀ k ω, -1 ≤ S k ω) (hZ : HasLaw Z (gaussianReal 0 1) ν)
    (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun (n : ℕ) => μ.real {ω |
      β ∈ scalarIVConfidenceInterval (fun k ω => 2 + S k ω)
        (fun k ω => β * (2 + S k ω) + S k ω) n ω c})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  have ht := scalarIVStudentized_coverage S Z hint hint2 hindep hident hcenter hsecond hZ c hc
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  exact (mem_scalarIVConfidenceInterval_model S β c n hn ω
    (ne_of_gt (scalarIVMean_regressor_pos S hbound n hn ω))).symm

/-- A sign disturbance generated by a binary draw. -/
def scalarIVSign (b : Bool) : ℝ := if b then 1 else -1

/-- Primitive symmetric binary sampling suffices for feasible IV interval coverage. -/
theorem bernoulliScalarIV_coverage
    (B : ℕ → Ω → Bool) (Z : Ω' → ℝ) (β : ℝ)
    (hindep : iIndepFun B μ) (hident : ∀ i, IdentDistrib (B i) (B 0) μ μ)
    (hB : HasLaw (B 0) (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) μ)
    (hZ : HasLaw Z (gaussianReal 0 1) ν) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun (n : ℕ) => μ.real {ω |
      β ∈ scalarIVConfidenceInterval (fun k ω => 2 + scalarIVSign (B k ω))
        (fun k ω => β * (2 + scalarIVSign (B k ω)) + scalarIVSign (B k ω)) n ω c})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let S : ℕ → Ω → ℝ := fun k ω => scalarIVSign (B k ω)
  have hs : Measurable scalarIVSign := measurable_of_finite _
  have hint : Integrable (S 0) μ :=
    hB.integrable_comp (integrable_bernoulliMeasure _ _ _ scalarIVSign)
  have hint2 : Integrable (fun ω => S 0 ω ^ 2) μ :=
    hB.integrable_comp (integrable_bernoulliMeasure _ _ _ (fun b => scalarIVSign b ^ 2))
  have hcenter : ∫ ω, S 0 ω ∂μ = 0 := by
    have ht := hB.integral_comp (f := scalarIVSign) hs.aestronglyMeasurable
    norm_num [S, scalarIVSign, integral_bernoulliMeasure, Function.comp_def] at ht
    exact ht
  have hsecond : ∫ ω, S 0 ω ^ 2 ∂μ = 1 := by
    simp [S, scalarIVSign]
  have hbound : ∀ k ω, -1 ≤ S k ω := by
    intro k ω
    dsimp [S, scalarIVSign]
    split <;> norm_num
  exact scalarIVConfidenceInterval_coverage S Z β hint hint2
    (hindep.comp (fun _ => scalarIVSign) (fun _ => hs))
    (fun i => (hident i).comp hs) hcenter hsecond hbound hZ c hc

end
end Econometrics.Estimation
