module

public import Econometrics.Causal.Randomization.ExposureVariance
import Mathlib.Data.Fintype.Powerset

/-!
# Survey totals under unequal-probability subset sampling

A survey design is a probability law on finite subsets of the population. It can assign
unequal probabilities and can concentrate on subsets of a fixed size. The estimand is the
finite population total. The exact variance and the observed variance estimators are
specializations of the shared signed Horvitz–Thompson theory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Econometrics.Statistics.SurveyTotal

/-- A survey law on subsets with positive first-order inclusion for every population unit. -/
structure Design (U : Type*) [MeasurableSpace (Finset U)] where
  law : Measure (Finset U)
  isProbability : IsProbabilityMeasure law
  inclusion_pos : ∀ i : U, 0 < law.real {s | i ∈ s}

namespace Design

variable {U : Type*} [MeasurableSpace (Finset U)]

instance (d : Design U) : IsProbabilityMeasure d.law := d.isProbability

/-- First-order inclusion probability. -/
noncomputable def inclusion (d : Design U) (i : U) : ℝ :=
  d.law.real {s | i ∈ s}

/-- Second-order inclusion probability. The diagonal equals first-order inclusion. -/
noncomputable def jointInclusion (d : Design U) (i j : U) : ℝ :=
  d.law.real {s | i ∈ s ∧ j ∈ s}

@[simp]
theorem jointInclusion_self (d : Design U) (i : U) : d.jointInclusion i i = d.inclusion i := by
  simp [jointInclusion, inclusion]

/-- The survey estimate sums inverse-inclusion-weighted values over the observed subset. -/
noncomputable def htTotal (d : Design U) (y : U → ℝ) (s : Finset U) : ℝ :=
  ∑ i ∈ s, y i / d.inclusion i

variable [Fintype U]

/-- Joint inclusion is zero exactly when every sample containing both units has zero mass. -/
theorem jointInclusion_eq_zero_iff (d : Design U) (i j : U) :
    d.jointInclusion i j = 0 ↔ ∀ s : Finset U, i ∈ s → j ∈ s → d.law {s} = 0 := by
  unfold jointInclusion
  rw [measureReal_eq_zero_iff]
  constructor
  · intro h s hi hj
    have hs : ({s} : Set (Finset U)) ⊆ {t | i ∈ t ∧ j ∈ t} :=
      Set.singleton_subset_iff.mpr (show i ∈ s ∧ j ∈ s from ⟨hi, hj⟩)
    exact measure_mono_null hs h
  · intro h
    have hset : {s : Finset U | i ∈ s ∧ j ∈ s} =
        ⋃ s : {s : Finset U // i ∈ s ∧ j ∈ s}, ({s.val} : Set (Finset U)) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · intro hs
        exact ⟨⟨s, hs⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact t.property
    rw [hset]
    exact measure_iUnion_null fun s => h s.val s.property.1 s.property.2

variable [MeasurableSingletonClass (Finset U)]

/-- A sampled subset selects precisely the units it contains. -/
def asExposureDesign (d : Design U) : Causal.ExposureVariance.Design U (Finset U) where
  law := d.law
  isProbability := d.isProbability
  selected i := {s | i ∈ s}
  measurable_selected _ := (Set.toFinite _).measurableSet
  marginal_pos := d.inclusion_pos

theorem htTotal_eq_htSum (d : Design U) (y : U → ℝ) :
    d.htTotal y = d.asExposureDesign.htSum y := by
  classical
  funext s
  have hfilter : Finset.univ.filter (fun i : U => i ∈ s) = s := by
    ext i
    simp
  calc
    d.htTotal y s = ∑ i, if i ∈ s then y i / d.inclusion i else 0 := by
      simpa only [htTotal, hfilter] using
        (Finset.sum_filter (s := Finset.univ) (fun i : U => i ∈ s) (fun i => y i / d.inclusion i))
    _ = d.asExposureDesign.htSum y s := by
      unfold Causal.ExposureVariance.Design.htSum
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;>
        simp [Causal.ExposureVariance.Design.htTerm, Causal.ExposureVariance.Design.marginal,
          asExposureDesign, inclusion, hi]

/-- The survey estimate is design-unbiased for the population total. -/
theorem integral_htTotal (d : Design U) (y : U → ℝ) :
    (∫ s, d.htTotal y s ∂d.law) = ∑ i, y i := by
  rw [d.htTotal_eq_htSum y]
  exact d.asExposureDesign.integral_htSum y

/-- The exact design variance is a sum over all ordered pairs, including the diagonal. -/
theorem variance_htTotal (d : Design U) (y : U → ℝ) :
    Var[d.htTotal y; d.law] =
      ∑ i, ∑ j, (d.jointInclusion i j - d.inclusion i * d.inclusion j) *
        (y i / d.inclusion i) * (y j / d.inclusion j) := by
  rw [d.htTotal_eq_htSum y]
  exact d.asExposureDesign.variance_htSum y

/-- Survey variance estimate from jointly sampled values. The mark profile only matters
at units present in the sample. -/
noncomputable def varianceEstimate (d : Design U) (mark : Finset U → U → ℝ) :
    Finset U → ℝ :=
  d.asExposureDesign.pairVarianceEstimate mark

/-- Survey variance estimate with the marginal-square correction for zero joint inclusion. -/
noncomputable def conservativeVarianceEstimate (d : Design U) (mark : Finset U → U → ℝ) :
    Finset U → ℝ :=
  d.asExposureDesign.conservativeVarianceEstimate mark

/-- The variance estimator is unchanged by modifying values outside the sampled subsets. -/
theorem varianceEstimate_congr_sampled (d : Design U) (mark mark' : Finset U → U → ℝ)
    (h : ∀ i s, i ∈ s → mark s i = mark' s i) :
    d.varianceEstimate mark = d.varianceEstimate mark' :=
  d.asExposureDesign.pairVarianceEstimate_congr_selected mark mark' h

/-- Positive second-order inclusion makes the observed variance estimator unbiased. -/
theorem integral_varianceEstimate_eq_variance (d : Design U) (mark : Finset U → U → ℝ)
    (y : U → ℝ) (hMark : ∀ i s, i ∈ s → mark s i = y i)
    (hPairs : ∀ i j, 0 < d.jointInclusion i j) :
    (∫ s, d.varianceEstimate mark s ∂d.law) = Var[d.htTotal y; d.law] := by
  rw [d.htTotal_eq_htSum y]
  exact d.asExposureDesign.integral_pairVarianceEstimate_eq_variance mark y hMark hPairs

/-- The zero-pair correction is conservative in design expectation for arbitrary signed
population values. -/
theorem variance_le_integral_conservativeVarianceEstimate (d : Design U)
    (mark : Finset U → U → ℝ) (y : U → ℝ) (hMark : ∀ i s, i ∈ s → mark s i = y i) :
    Var[d.htTotal y; d.law] ≤ ∫ s, d.conservativeVarianceEstimate mark s ∂d.law := by
  rw [d.htTotal_eq_htSum y]
  exact d.asExposureDesign.variance_le_integral_conservativeVarianceEstimate mark y hMark

end Design

end Econometrics.Statistics.SurveyTotal
