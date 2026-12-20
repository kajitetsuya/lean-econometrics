module

public import Econometrics.Statistics.Testing.BoundedMartingale
public import Econometrics.Inference.AdaptiveTwoArm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Reversal assignment with two possible propensities

The next treatment probability is 2/3 following control and 1/3 following
treatment. With outcomes 1 and −1 the inverse-propensity score has conditional
mean 2 and variance 1/2 at either propensity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open Econometrics.Statistics.AdaptiveTwoArm Econometrics.Statistics.BoundedMartingale
open scoped Topology ProbabilityTheory NNReal

noncomputable section
namespace Econometrics.Statistics.Reversal

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

def policy (A : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1/3
  | k+1 => fun ω => 2/3 - A k ω / 3

theorem policy_values {A : ℕ → Ω → ℝ} (hb : ∀ k ω, A k ω = 0 ∨ A k ω = 1)
    (k : ℕ) (ω : Ω) : policy A k ω = 1/3 ∨ policy A k ω = 2/3 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k => rcases hb k ω with h | h <;> norm_num [policy, h]

def design (ℱ : Filtration ℕ m) (A : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k+1)] (A k))
    (hb : ∀ k ω, A k ω = 0 ∨ A k ω = 1)
    (hlaw : ∀ k, μ[A k | ℱ k] =ᵐ[μ] policy A k) : Design μ where
  filtration := ℱ
  arm := A
  propensity := policy A
  adapted := had
  predictable k := by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k => exact stronglyMeasurable_const.sub ((had k).div stronglyMeasurable_const)
  binary := hb
  overlap k ω := by
    rcases policy_values hb k ω with h | h <;> rw [h] <;> norm_num
  law := hlaw

section
variable (D : Design μ) (hp : ∀ k ω, D.propensity k ω = 1/3 ∨ D.propensity k ω = 2/3)
include hp

omit [IsProbabilityMeasure μ] in
theorem support (k : ℕ) (ω : Ω) :
    D.centeredScore k ω = 1 ∨ D.centeredScore k ω = -1/2 := by
  rcases hp k ω with h | h <;> rcases D.binary k ω with ha | ha <;>
    norm_num [Design.centeredScore, Design.workedScore, Design.score,
      Design.observedOutcome, h, ha]

theorem difference :
    Difference μ D.filtration (centered D.workedScore 2) 1 := by
  have bound (k : ℕ) (ω : Ω) : |D.centeredScore k ω| ≤ 1 := by
    rcases support D hp k ω with h | h <;> norm_num [h]
  refine ⟨D.centeredScore_adapted, ?_, fun k => Eventually.of_forall (bound k)⟩
  intro k
  have hm := D.score_condExp 1 (-1) k (δ := 1/3) (by norm_num) (fun ω => by
    rcases hp k ω with h | h <;> norm_num [h])
  have hi : Integrable (D.workedScore k) μ := by
    refine (integrable_const (3 : ℝ)).mono'
      ((D.score_adapted 1 (-1) k).mono (D.filtration.le _)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    have hh := abs_le.mp (bound k ω)
    unfold Design.centeredScore at hh
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change μ[D.workedScore k - (fun _ => (2 : ℝ)) | D.filtration k] =ᵐ[μ] _
  refine (condExp_sub hi (integrable_const _) _).trans ?_
  rw [condExp_const (D.filtration.le k)]
  filter_upwards [hm] with ω hw
  simp only [Design.workedScore, Pi.sub_apply, hw, Pi.zero_apply]
  norm_num

theorem cond_variance (k : ℕ) :
    BoundedMartingale.predictable μ D.filtration (centered D.workedScore 2) k =ᵐ[μ]
      fun _ => 1/2 := by
  have he (ω : Ω) : D.centeredScore k ω ^ 2 = (1/2)*D.centeredScore k ω + 1/2 := by
    rcases support D hp k ω with h | h <;> norm_num [h]
  change μ[(fun ω => D.centeredScore k ω ^ 2) | D.filtration k] =ᵐ[μ] _
  simp_rw [he]
  have hh := difference D hp
  have hi : Integrable (D.centeredScore k) μ := (hh.memLp k).integrable (by norm_num)
  refine (condExp_add (hi.smul (1/2 : ℝ)) (integrable_const (1/2 : ℝ)) (D.filtration k)).trans ?_
  rw [condExp_const (D.filtration.le k)]
  have hm : μ[D.centeredScore k | D.filtration k] =ᵐ[μ] 0 := hh.centered k
  filter_upwards [condExp_smul (1/2 : ℝ) (D.centeredScore k) (D.filtration k), hm] with ω hw hω
  simp only [Pi.add_apply, hw, Pi.smul_apply, hω, Pi.zero_apply, smul_zero, zero_add]

theorem predictable_consistent :
    TendstoInMeasure μ
      (BoundedMartingale.average (BoundedMartingale.predictable μ D.filtration (centered D.workedScore 2)))
      atTop (fun _ => (1/2 : ℝ)) := by
  have he : ∀ᶠ n in atTop, BoundedMartingale.average
      (BoundedMartingale.predictable μ D.filtration (centered D.workedScore 2)) n
      =ᵐ[μ] fun _ => (1/2 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    filter_upwards [ae_all_iff.mpr (cond_variance D hp)] with ω hw
    simp only [BoundedMartingale.average, hw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (by positivity) _
  exact TendstoInMeasure.congr' (he.mono fun _ h => h.symm) EventuallyEq.rfl
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds))

theorem variance_consistent :
    TendstoInMeasure μ (varianceEstimate D.workedScore) atTop (fun _ => (1/2 : ℝ)) :=
  varianceEstimate_consistent (difference D hp) (predictable_consistent D hp)

end

theorem reversal_coverage (ℱ : Filtration ℕ m) (A : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k+1)] (A k))
    (hb : ∀ k ω, A k ω = 0 ∨ A k ω = 1)
    (hlaw : ∀ k, μ[A k | ℱ k] =ᵐ[μ] policy A k)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun n => μ.real {ω | (2 : ℝ) ∈
      interval (design ℱ A had hb hlaw).workedScore n α ω}) atTop (𝓝 (1-α)) := by
  let D := design ℱ A had hb hlaw
  have hp : ∀ k ω, D.propensity k ω = 1/3 ∨ D.propensity k ω = 2/3 := policy_values hb
  exact coverage (v := ⟨1/2, by norm_num⟩) (difference D hp)
    (predictable_consistent D hp) (by change (0 : ℝ) < 1/2; norm_num) ha ha'

end Econometrics.Statistics.Reversal
