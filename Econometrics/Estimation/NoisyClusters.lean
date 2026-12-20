module

public import Econometrics.Estimation.NoisyLearners
public import Econometrics.Statistics.Sampling.ClusterVariance
import Mathlib.Tactic

/-! # Noisy adjustment by independent cluster

A cluster is encoded by a single
observation z. Every member has that observation, including treatment and
outcome. Independent sampling and parity folds are indexed by cluster.
The denominator 3/2 is known under fair cluster-level X. The point
estimator averages normalized totals, without estimating a denominator.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Econometrics.Estimation
open Econometrics.Estimation.ScoreRecovery
open scoped Topology ProbabilityTheory
namespace Econometrics.NoisyAdjustment.Clusters
noncomputable section

def count (x : Bool) : ℕ := if x then 2 else 1
def weight (x : Bool) : ℝ := count x / (3/2 : ℝ)
def individual (m : Bool → ℝ) := (2 * m true + m false)/3
def total (p m : Bool → ℝ) (z : Obs) := weight z.1 * score p m z

variable {p m : Bool → ℝ} (hp : Valid p) (hm : Valid m)

theorem total_eq (z : Obs) :
    total p m z = (∑ _ ∈ Finset.range (count z.1), score p m z) / (3/2) := by
  simp [total, weight]
  ring

theorem mean_count : (∫ z, (count z.1 : ℝ) ∂law hp hm) = 3/2 := by
  rw [expectation]
  simp [cell, target, count]
  ring

theorem weighting :
    target m = (∫ z, m z.1 ∂law hp hm) ∧
    individual m = (∫ z, (count z.1 : ℝ) * m z.1 ∂law hp hm) /
      (∫ z, (count z.1 : ℝ) ∂law hp hm) := by
  rw [mean_count, expectation, expectation]
  constructor <;> simp [individual, target, cell, count] <;> ring

theorem distinct_targets : target design = 1/2 ∧ individual design = 7/12 ∧
    target design ≠ individual design := by norm_num [target, individual, design]

theorem mean_total : (∫ z, total p m z ∂law hp hm) = individual m := by
  rw [expectation]
  simp [total, weight, cell, count, individual, target, score, bit]
  ring

/-- Squared size weights enter both noise and between-stratum variation. -/
def component (p m : Bool → ℝ) (x : Bool) :=
  weight x ^ 2 * (m x * (1 - m x) / p x) + (weight x * m x - individual m)^2

theorem second_moment (gp : OnGrid p) :
    (∫ z, (total p m z - individual m)^2 ∂law hp hm) = target (component p m) := by
  rw [expectation]
  apply congrArg target
  funext x
  have hx := (gp.interior x).1.ne'
  simp [component, cell, total, score, bit]
  field_simp
  ring

theorem positive (gp : OnGrid p) (gm : OnGrid m) : 0 < target (component p m) := by
  have pos (x : Bool) : 0 < component p m x := by
    have hw : 0 < weight x := by cases x <;> norm_num [weight, count]
    have h₁ := (gp.interior x).1
    have h₂ := (gm.interior x).1
    have h₃ := sub_pos.mpr (gm.interior x).2
    unfold component
    positivity
  exact div_pos (add_pos (pos true) (pos false)) (by norm_num)

variable {Ω : Type*} (obs : ℕ → Ω → Obs)

def fitted (n : ℕ) (ω : Ω) (k : ℕ) := weight (obs k ω).1 * learned obs n ω k

theorem replace (n : ℕ) (ω : Ω) (hw : ω ∉ bad p m obs n) (k : ℕ) :
    fitted obs n ω k = total p m (obs k ω) := by
  rw [fitted, learned_eq obs n ω hw k, total]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hobs : ∀ k, Measurable (obs k)) (hi : iIndepFun obs μ)
  (hl : ∀ k, HasLaw (obs k) (law hp hm) μ)

omit [IsProbabilityMeasure μ] in
include hl hobs in
theorem variance (gp : OnGrid p) (k : ℕ) :
    Var[fun ω => total p m (obs k ω); μ] = target (component p m) := by
  have hf := measurable_of_finite (total p m)
  have hk : Measurable (fun ω => total p m (obs k ω)) := hf.comp (hobs k)
  have he : (∫ x, total p m (obs k x) ∂μ) = individual m :=
    ((hl k).integral_comp (f := total p m) hf.aestronglyMeasurable).trans (mean_total hp hm)
  rw [variance_eq_integral hk.aemeasurable, he]
  exact ((hl k).integral_comp (f := fun z => (total p m z - individual m)^2)
    (measurable_of_finite _).aestronglyMeasurable).trans (second_moment hp hm gp)

include hi hl hobs in
/-- Applied to unscaled centered cluster totals. -/
theorem squares_bound (gp : OnGrid p) (n : ℕ) :
    Var[fun ω => ∑ k ∈ Finset.range n, (total p m (obs k ω) - individual m)^2; μ] ≤
      (∑ z, |total p m z - individual m|)^2 * (n * target (component p m)) := by
  let f (z : Obs) := total p m z - individual m
  have hf := measurable_of_finite f
  have he (k : ℕ) : (∫ ω, f (obs k ω)^2 ∂μ) = target (component p m) :=
    ((hl k).integral_comp (f := fun z => f z ^ 2)
      (measurable_of_finite _).aestronglyMeasurable).trans (second_moment hp hm gp)
  have hb := Econometrics.Statistics.IndependentClusters.variance_sum_squares_le
    (fun k ω => f (obs k ω)) n (fun k => hf.comp (hobs k))
    (hi.comp (fun _ => f) (fun _ => hf)) (∑ z, |f z|)
    (fun k => ae_of_all _ fun ω => Finset.single_le_sum (f := fun z => |f z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (obs k ω)))
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
  exact hb

include hi hl hobs in
theorem individual_coverage (gp : OnGrid p) (gm : OnGrid m) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => μ.real {ω | individual m ∈ scoreConfidenceSet (fitted obs) c n ω})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-c) c))) := by
  let Y (k : ℕ) (ω : Ω) := total p m (obs k ω)
  have hs := measurable_of_finite (total p m)
  have hY (k : ℕ) : Measurable (Y k) := hs.comp (hobs k)
  have hmean : (∫ ω, Y 0 ω ∂μ) = individual m :=
    ((hl 0).integral_comp (f := total p m) hs.aestronglyMeasurable).trans (mean_total hp hm)
  have hv : 0 < Var[Y 0; μ] := (variance hp hm obs hobs hl gp 0).symm ▸ positive gp gm
  have hfit (n k : ℕ) : Measurable (fun ω => fitted obs n ω k) :=
    ((measurable_of_finite weight).comp (hobs k).fst).mul (meas_learned obs hobs n k)
  exact scoreConfidenceSet_coverage (fitted obs) Y hfit hY
    (hi.comp (fun _ => total p m) (fun _ => hs))
    (fun k => ((hl k).identDistrib (hl 0)).comp hs)
    (finite_lp obs (total p m) _ (hobs 0)) _ hmean _ (Real.sqrt_pos.mpr hv)
    (Real.sq_sqrt hv.le).symm _ (bad_tendsto hp hm obs hobs hi hl gp gm)
    (fun n ω hw k _ => replace obs n ω hw k) c hc

/-- Dominant cluster stress test. With n+1 copies of one record the average
of any fixed standardized individual score is a finite-valued variable. -/
theorem dominant_failure (f : Obs → ℝ) :
    ¬ TendstoInDistribution
      (fun n : ℕ => fun z : Obs => (∑ _ ∈ Finset.range (n+1), f z) / ((n:ℝ)+1))
      atTop id (fun _ => law hp hm) (gaussianReal 0 1) := by
  intro h
  have heq (n : ℕ) (z : Obs) :
      (∑ _ ∈ Finset.range (n+1), f z) / ((n:ℝ)+1) = f z := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel_left₀ _ (by positivity)]
  simp only [heq] at h
  have hf := measurable_of_finite f
  have he := tendstoInDistribution_unique _ (tendstoInDistribution_const hf.aemeasurable) h
  have hs := Set.finite_range f
  have hn := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by simp)
  have ha := congrArg (fun ν : Measure ℝ => ν (Set.range f)) he
  simp only [Measure.map_apply hf hs.measurableSet, Measure.map_id, Set.preimage_range,
    measure_univ, hs.measure_zero (gaussianReal 0 1)] at ha
  exact one_ne_zero ha

end
end Econometrics.NoisyAdjustment.Clusters
