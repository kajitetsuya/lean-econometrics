module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Synthetic controls in a finite factor model -/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.SyntheticControl

/-- The coefficients are common across units. Unit `none` is treated and
`some j` is donor `j`. Shocks remain explicit in the untreated outcome. -/
structure FactorModel (J X K T : Type*) where
  common : T → ℝ
  predictor : Option J → X → ℝ
  loading : Option J → K → ℝ
  predictorCoefficient : T → X → ℝ
  factor : T → K → ℝ
  shock : Option J → T → ℝ

/-- A convex combination of donors. -/
structure DonorWeights (J : Type*) [Fintype J] where
  weight : J → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  normalized : ∑ j, weight j = 1

variable {J X K T : Type*} [Fintype J] [Fintype X] [Fintype K]

namespace DonorWeights

/-- Evaluate the synthetic donor outcome. -/
noncomputable def synthetic (w : DonorWeights J) (y : J → ℝ) : ℝ :=
  ∑ j, w.weight j * y j

/-- The treated value less the donor-weighted synthetic value. -/
noncomputable def gap (w : DonorWeights J) (y : Option J → ℝ) : ℝ :=
  y none - w.synthetic fun j => y (some j)

theorem gap_const (w : DonorWeights J) (a : ℝ) : w.gap (fun _ => a) = 0 := by
  unfold gap synthetic
  rw [← Finset.sum_mul, w.normalized, one_mul, sub_self]

theorem gap_add (w : DonorWeights J) (f g : Option J → ℝ) :
    w.gap (fun j => f j + g j) = w.gap f + w.gap g := by
  unfold gap synthetic
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem gap_mul_left (w : DonorWeights J) (a : ℝ) (f : Option J → ℝ) :
    w.gap (fun j => a * f j) = a * w.gap f := by
  unfold gap synthetic
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gap_finsetSum (w : DonorWeights J) {I : Type*} (s : Finset I) (f : I → Option J → ℝ) :
    w.gap (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, w.gap (f i) := by
  unfold gap synthetic
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), ← Finset.sum_sub_distrib]

end DonorWeights

namespace FactorModel

/-- Untreated outcomes under the factor model. -/
noncomputable def untreated (m : FactorModel J X K T) (u : Option J) (t : T) : ℝ :=
  m.common t + (∑ x, m.predictorCoefficient t x * m.predictor u x) +
    (∑ k, m.factor t k * m.loading u k) + m.shock u t

noncomputable def predictorGap (m : FactorModel J X K T) (w : DonorWeights J) (t : T) : ℝ :=
  ∑ x, m.predictorCoefficient t x * w.gap (fun u => m.predictor u x)

noncomputable def factorGap (m : FactorModel J X K T) (w : DonorWeights J) (t : T) : ℝ :=
  ∑ k, m.factor t k * w.gap (fun u => m.loading u k)

noncomputable def shockGap (m : FactorModel J X K T) (w : DonorWeights J) (t : T) : ℝ :=
  w.gap fun u => m.shock u t

noncomputable def predictionError (m : FactorModel J X K T) (w : DonorWeights J) (t : T) : ℝ :=
  w.gap fun u => m.untreated u t

/-- Unit-normalized donor weights remove the common date effect. -/
theorem predictionError_eq (m : FactorModel J X K T) (w : DonorWeights J) (t : T) :
    m.predictionError w t = m.predictorGap w t + m.factorGap w t + m.shockGap w t := by
  unfold predictionError untreated predictorGap factorGap shockGap
  simp only [w.gap_add, w.gap_const, w.gap_finsetSum, w.gap_mul_left, zero_add]

/-- The post-period factor direction is expressed in the span of pre-period
factor vectors. The coefficients carry the strength of the pre-period fit. -/
def PreSpan (m : FactorModel J X K T) (pre : Finset T) (coeff : T → ℝ) (post : T) : Prop :=
  ∀ k, m.factor post k = ∑ t ∈ pre, coeff t * m.factor t k

omit [Fintype X] in
theorem factorGap_eq_pre (m : FactorModel J X K T) (w : DonorWeights J)
    {pre : Finset T} {coeff : T → ℝ} {post : T} (h : m.PreSpan pre coeff post) :
    m.factorGap w post = ∑ t ∈ pre, coeff t * m.factorGap w t := by
  unfold PreSpan at h
  unfold factorGap
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := pre)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The post-period error uses observable pre-period errors plus predictor and
shock imbalances. Pre-period observations in this result are untreated. -/
theorem predictionError_eq_pre (m : FactorModel J X K T) (w : DonorWeights J)
    {pre : Finset T} {coeff : T → ℝ} {post : T} (h : m.PreSpan pre coeff post) :
    m.predictionError w post = m.predictorGap w post + m.shockGap w post +
      ∑ t ∈ pre, coeff t * (m.predictionError w t - m.predictorGap w t - m.shockGap w t) := by
  rw [m.predictionError_eq w post, m.factorGap_eq_pre w h]
  have ht (t : T) : m.predictionError w t - m.predictorGap w t - m.shockGap w t = m.factorGap w t := by
    rw [m.predictionError_eq w t]
    ring
  simp only [ht]
  ring

/-- Exact predictor and pre-period outcome balance give recovery under the span
condition when the relevant shock gaps vanish. -/
theorem exact_recovery (m : FactorModel J X K T) (w : DonorWeights J)
    {pre : Finset T} {coeff : T → ℝ} {post : T} (hspan : m.PreSpan pre coeff post)
    (hpred : ∀ x, w.gap (fun u => m.predictor u x) = 0)
    (hpre : ∀ t ∈ pre, m.predictionError w t = 0)
    (hshock : ∀ t ∈ pre, m.shockGap w t = 0) (hpost : m.shockGap w post = 0) :
    m.predictionError w post = 0 := by
  have hp (t : T) : m.predictorGap w t = 0 := by simp [predictorGap,hpred]
  simp only [m.predictionError_eq_pre w hspan, hp, hpost, add_zero, zero_add]
  apply Finset.sum_eq_zero
  intro t ht
  simp [hpre t ht, hshock t ht]

/-- The pre-period fit controls post-period prediction error with explicit
predictor and shock contributions. -/
theorem abs_predictionError_le (m : FactorModel J X K T) (w : DonorWeights J)
    {pre : Finset T} {coeff : T → ℝ} {post : T} (h : m.PreSpan pre coeff post) :
    |m.predictionError w post| ≤ |m.predictorGap w post| + |m.shockGap w post| +
      ∑ t ∈ pre, |coeff t| *
        (|m.predictionError w t| + |m.predictorGap w t| + |m.shockGap w t|) := by
  rw [m.predictionError_eq_pre w h]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  have htri (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  exact mul_le_mul_of_nonneg_left
    ((htri _ _).trans (add_le_add (htri _ _) le_rfl)) (abs_nonneg _)

/-- Error of the estimated treatment contrast from using the synthetic donor. -/
theorem treatmentContrast_error (m : FactorModel J X K T) (w : DonorWeights J) (post : T)
    (observed : ℝ) :
    (observed - w.synthetic (fun j => m.untreated (some j) post)) -
      (observed - m.untreated none post) = m.predictionError w post := by
  unfold predictionError DonorWeights.gap
  ring

end FactorModel
end Econometrics.Causal.SyntheticControl
