module

public import Econometrics.Inference.BinaryLogit
public import Econometrics.Inference.EfficientScore
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-! # Efficient slope score in the symmetric two-group logit experiment -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace BigOperators

namespace Econometrics.Inference.BinaryLogit

open Econometrics.Statistics

/-- Intercept score at intercept and slope both equal to zero. -/
noncomputable def interceptScoreAtZero (z : Record) : ℝ := (if z.2 then 1 else 0) - 1/2

/-- Slope score at intercept and slope both equal to zero. -/
noncomputable def slopeScoreAtZero (z : Record) : ℝ := (if z.1 then 1 else -1) * interceptScoreAtZero z

theorem benchmarkScore_memLp (f : Record → ℝ) : MemLp f 2 benchmarkLaw := by
  classical
  refine MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ z : Record, ‖f z‖) (ae_of_all _ fun z ↦ ?_)
  exact Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ z)

noncomputable def interceptScoreLp : Lp ℝ 2 benchmarkLaw :=
  (benchmarkScore_memLp interceptScoreAtZero).toLp interceptScoreAtZero

noncomputable def slopeScoreLp : Lp ℝ 2 benchmarkLaw :=
  (benchmarkScore_memLp slopeScoreAtZero).toLp slopeScoreAtZero

theorem interceptScoreLp_ae : interceptScoreLp =ᵐ[benchmarkLaw] interceptScoreAtZero :=
  (benchmarkScore_memLp interceptScoreAtZero).coeFn_toLp

theorem slopeScoreLp_ae : slopeScoreLp =ᵐ[benchmarkLaw] slopeScoreAtZero :=
  (benchmarkScore_memLp slopeScoreAtZero).coeFn_toLp

theorem integral_interceptScoreAtZero : ∫ z, interceptScoreAtZero z ∂benchmarkLaw = 0 := by
  rw [integral_benchmarkLaw, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  norm_num [interceptScoreAtZero]

theorem integral_slopeScoreAtZero : ∫ z, slopeScoreAtZero z ∂benchmarkLaw = 0 := by
  norm_num [integral_benchmarkLaw, slopeScoreAtZero, interceptScoreAtZero,
    Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable def interceptTangent : Submodule ℝ (Lp ℝ 2 benchmarkLaw) := ℝ ∙ interceptScoreLp

instance : interceptTangent.HasOrthogonalProjection := by unfold interceptTangent; infer_instance

theorem interceptSlopeScore_inner : ⟪interceptScoreLp, slopeScoreLp⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, interceptScoreAtZero z * slopeScoreAtZero z ∂benchmarkLaw := by
      refine integral_congr_ae ?_
      filter_upwards [interceptScoreLp_ae, slopeScoreLp_ae] with z h₀ h₁
      rw [h₀, h₁, Real.inner_apply, mul_comm]
    _ = 0 := by
      norm_num [integral_benchmarkLaw, interceptScoreAtZero, slopeScoreAtZero,
        Fintype.sum_prod_type, Fintype.sum_bool]

theorem interceptScore_normSq : ‖interceptScoreLp‖ ^ 2 = 1 / 4 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, interceptScoreAtZero z ^ 2 ∂benchmarkLaw := by
      refine integral_congr_ae ?_
      filter_upwards [interceptScoreLp_ae] with z hz
      rw [hz, Real.inner_apply, pow_two]
    _ = 1 / 4 := by
      norm_num [integral_benchmarkLaw, interceptScoreAtZero, Fintype.sum_prod_type, Fintype.sum_bool]

theorem slopeScore_normSq : ‖slopeScoreLp‖ ^ 2 = 1 / 4 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, slopeScoreAtZero z ^ 2 ∂benchmarkLaw := by
      refine integral_congr_ae ?_
      filter_upwards [slopeScoreLp_ae] with z hz
      rw [hz, Real.inner_apply, pow_two]
    _ = 1 / 4 := by
      norm_num [integral_benchmarkLaw, slopeScoreAtZero, interceptScoreAtZero,
        Fintype.sum_prod_type, Fintype.sum_bool]

/-- At the symmetric balance point there is zero adjustment for the unknown intercept. -/
theorem efficientSlopeScore_eq : efficientScore interceptTangent slopeScoreLp = slopeScoreLp := by
  unfold interceptTangent
  simp [efficientScore_singleton, interceptSlopeScore_inner]

theorem efficientSlopeInformation_eq : ‖efficientScore interceptTangent slopeScoreLp‖ ^ 2 = 1 / 4 := by
  rw [efficientSlopeScore_eq, slopeScore_normSq]

theorem inverse_efficientSlopeInformation : (‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹ = 4 := by
  rw [efficientSlopeInformation_eq]
  norm_num

/-- The influence function used by the fitted slope is the efficient score
multiplied by the inverse efficient information. -/
theorem slopeInfluence_eq_efficientScore :
    slopeInfluence =ᵐ[benchmarkLaw] fun z ↦
      (‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹ *
        efficientScore interceptTangent slopeScoreLp z := by
  rw [inverse_efficientSlopeInformation, efficientSlopeScore_eq]
  filter_upwards [slopeScoreLp_ae] with z hz
  rw [hz]
  rcases z with ⟨g,y⟩
  cases g <;> cases y <;>
    norm_num [slopeInfluence, groupScore, successIndicator, groupIndicator, slopeScoreAtZero,
      interceptScoreAtZero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → Record}

theorem fittedSlope_efficientRepresentation {K : ℝ} (hK : 0 < K)
    (hInd : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hZ : ∀ i, Measurable (Z i)) :
    TendstoInMeasure μ (fun (n : ℕ) z ↦ Real.sqrt n * (fit K Z n z).2 -
      normalizedScore Z (fun x ↦ (‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹ *
        efficientScore interceptTangent slopeScoreLp x) n z) atTop (fun _ ↦ 0) := by
  refine (slope_asymptoticallyLinear hK hInd hLaw hZ).congr_left fun n ↦ ?_
  have hAE (i : ℕ) :
      (fun z ↦ slopeInfluence (Z i z)) =ᵐ[μ] fun z ↦
        (‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹ *
          efficientScore interceptTangent slopeScoreLp (Z i z) :=
    ((hLaw i).ae_iff (measurable_of_finite _)).2 slopeInfluence_eq_efficientScore
  filter_upwards [ae_all_iff.2 hAE] with z hz
  unfold normalizedScore
  rw [show (∑ i ∈ Finset.range n, slopeInfluence (Z i z)) = ∑ i ∈ Finset.range n,
      (‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹ *
        efficientScore interceptTangent slopeScoreLp (Z i z) from
      Finset.sum_congr rfl (fun i _ ↦ hz i)]

/-- The fitted slope limit attains the inverse efficient information in this benchmark. -/
theorem fittedSlope_efficientLimit {K : ℝ} (hK : 0 < K)
    (hInd : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hZ : ∀ i, Measurable (Z i)) :
    TendstoInDistribution (fun (n : ℕ) z ↦ Real.sqrt n * (fit K Z n z).2)
      atTop id (fun _ ↦ μ)
      (gaussianReal 0 ((‖efficientScore interceptTangent slopeScoreLp‖ ^ 2)⁻¹).toNNReal) := by
  simpa [inverse_efficientSlopeInformation] using slope_clt hK hInd hLaw hZ

end Econometrics.Inference.BinaryLogit
