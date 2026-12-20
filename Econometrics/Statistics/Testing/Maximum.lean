module

public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Mathlib.Probability.CDF
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Exact calibration of a finite maximum


A common cutoff for a fixed nonempty finite family is calibrated under the
joint reference law. Dependence and singular covariance are allowed. No
selection of binding moments or estimation of a reference law is assumed.
-/

@[expose] public section

namespace Econometrics.Statistics

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {I Ω' : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Ω']
  {Z : Ω' → I → ℝ} {ν : Measure Ω'}

private theorem continuous_maximum :
    Continuous (fun x : I → ℝ => Finset.univ.sup' Finset.univ_nonempty x) :=
  Continuous.finset_sup'_apply (f := fun i (x : I → ℝ) => x i)
    Finset.univ_nonempty fun i _ => continuous_apply i

/-- A finite maximum can have an atom only at a marginal atom.
-/
theorem nullSingletonClass_finiteMaximum (hZ : AEMeasurable Z ν)
    (ha : ∀ i c, ν {ω | Z ω i = c} = 0) :
    NullSingletonClass (ν.map (fun ω => Finset.univ.sup' Finset.univ_nonempty (Z ω))) := by
  constructor
  intro c
  have hm : AEMeasurable (fun ω => Finset.univ.sup' Finset.univ_nonempty (Z ω)) ν :=
    continuous_maximum.measurable.comp_aemeasurable hZ
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton c)]
  refine measure_mono_null (t := ⋃ i, {ω | Z ω i = c}) ?_
    (measure_iUnion_null fun i => ha i c)
  intro ω hω
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z ω)
  exact mem_iUnion.mpr ⟨i, hi.symm.trans hω⟩

variable [IsProbabilityMeasure ν]

/-- A common threshold attaining the requested joint acceptance probability.
The threshold need not be unique. -/
theorem exists_joint_cutoff (hZ : AEMeasurable Z ν)
    (ha : ∀ i c, ν {ω | Z ω i = c} = 0) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    ∃ c : ℝ, ν.real {ω | ∀ i, Z ω i ≤ c} = 1 - α := by
  let M := fun ω => Finset.univ.sup' Finset.univ_nonempty (Z ω)
  let ρ := ν.map M
  have hm : AEMeasurable M ν := continuous_maximum.measurable.comp_aemeasurable hZ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have : NullSingletonClass ρ := nullSingletonClass_finiteMaximum hZ ha
  have hc : Continuous (cdf ρ : ℝ → ℝ) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h : ENNReal.ofReal (cdf ρ x - Function.leftLim (cdf ρ) x) = 0 := by
      rw [← StieltjesFunction.measure_singleton, measure_cdf, measure_singleton]
    exact (cdf ρ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
      ((le_antisymm ((cdf ρ).mono.leftLim_le le_rfl)
        (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h))).trans ((cdf ρ).rightLim_eq x).symm)
  obtain ⟨a,hlo⟩ := ((tendsto_cdf_atBot ρ).eventually (gt_mem_nhds (sub_pos.mpr hα.2))).exists
  obtain ⟨b,hhi⟩ := ((tendsto_cdf_atTop ρ).eventually (lt_mem_nhds (sub_lt_self 1 hα.1))).exists
  obtain ⟨c,he⟩ := intermediate_value_univ a b hc ⟨hlo.le,hhi.le⟩
  refine ⟨c,?_⟩
  rw [← he, cdf_eq_real, measureReal_def, measureReal_def]
  change _ = ((ν.map M) (Iic c)).toReal
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
  have hset : M ⁻¹' Iic c = {ω | ∀ i, Z ω i ≤ c} := by
    ext ω
    simp [M, Finset.sup'_le_iff]
  rw [hset]

/-- For vector weak convergence and an atomless reference in each coordinate,
the common-cutoff acceptance probability converges. Row spaces can change.
-/
theorem tendsto_measureReal_joint_le {κ : Type*} {l : Filter κ} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : κ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : (n : κ) → Ω n → I → ℝ}
    (h : TendstoInDistribution X l Z μ ν)
    (ha : ∀ i c, ν {ω | Z ω i = c} = 0) (c : ℝ) :
    Tendsto (fun n => (μ n).real {ω | ∀ i, X n ω i ≤ c}) l
      (𝓝 (ν.real {ω | ∀ i, Z ω i ≤ c})) := by
  have H := h.continuous_comp continuous_maximum
  have hnull := nullSingletonClass_finiteMaximum h.aemeasurable_limit ha
  have hb : (ν.map (fun ω => Finset.univ.sup' Finset.univ_nonempty (Z ω))) (frontier (Iic c)) = 0 :=
    measure_mono_null (frontier_Iic_subset c) (measure_singleton c)
  simpa [Function.comp_def, Finset.sup'_le_iff] using
    tendsto_measureReal_acceptance H measurableSet_Iic hb

end Econometrics.Statistics
