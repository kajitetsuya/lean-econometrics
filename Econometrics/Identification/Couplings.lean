module

public import Econometrics.Identification.SharpBounds
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Identification with fixed marginal laws and unrestricted dependence -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Econometrics.Identification

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {π ρ : Measure (X × Y)}

/-- Joint measures with the specified marginals. -/
def couplings (μ : Measure X) (ν : Measure Y) : Set (Measure (X × Y)) :=
  {π | π.fst = μ ∧ π.snd = ν}

theorem couplings_nonempty (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : (couplings μ ν).Nonempty :=
  ⟨μ.prod ν, Measure.fst_prod, Measure.snd_prod⟩

theorem coupling_probability [IsProbabilityMeasure μ] (h : π ∈ couplings μ ν) :
    IsProbabilityMeasure π :=
  ⟨by rw [← Measure.fst_univ, h.1, measure_univ]⟩

/-- Mixture with weight r on the second measure, used for r in [0,1]. -/
def lawMix (π ρ : Measure X) (r : ℝ) : Measure X :=
  ENNReal.ofReal (1-r) • π + ENNReal.ofReal r • ρ

variable {r : ℝ}

theorem lawMix_mem (hp : π ∈ couplings μ ν) (hq : ρ ∈ couplings μ ν)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : lawMix π ρ r ∈ couplings μ ν := by
  have he : ENNReal.ofReal (1-r) + ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr') hr, sub_add_cancel, ENNReal.ofReal_one]
  constructor
  · rw [lawMix, Measure.fst_add, Measure.fst, Measure.fst, Measure.map_smul,
      Measure.map_smul, ← Measure.fst, ← Measure.fst, hp.1, hq.1, ← add_smul, he, one_smul] <;>
      exact measurable_fst.aemeasurable
  · rw [lawMix, Measure.snd_add, Measure.snd, Measure.snd, Measure.map_smul,
      Measure.map_smul, ← Measure.snd, ← Measure.snd, hp.2, hq.2, ← add_smul, he, one_smul] <;>
      exact measurable_snd.aemeasurable

theorem lawMix_real (π ρ : Measure X) [IsFiniteMeasure π] [IsFiniteMeasure ρ]
    (s : Set X) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (lawMix π ρ r).real s = (1-r)*π.real s + r*ρ.real s := by
  rw [lawMix, measureReal_add_apply
    (by rw [Measure.smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (by rw [Measure.smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hr')]

theorem integral_lawMix {π ρ : Measure X} {f : X → ℝ}
    (hp : Integrable f π) (hq : Integrable f ρ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∫ x, f x ∂lawMix π ρ r = (1-r)*(∫ x, f x ∂π) + r*(∫ x, f x ∂ρ) := by
  rw [lawMix, integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top)
    (hq.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (sub_nonneg.mpr hr')]
  rfl

/-- Affine functionals attain every value between any two feasible values. -/
theorem ordConnected_coupling_image {t : Measure (X × Y) → ℝ}
    (h : ∀ π ∈ couplings μ ν, ∀ ρ ∈ couplings μ ν, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      t (lawMix π ρ r) = (1-r)*t π + r*t ρ) :
    OrdConnected (t '' couplings μ ν) := by
  apply ordConnected_of_mix
  rintro _ ⟨π, hp, rfl⟩ _ ⟨ρ, hq, rfl⟩ r hr hr'
  exact ⟨_, lawMix_mem hp hq hr hr', h π hp ρ hq r hr hr'⟩

theorem ordConnected_coupling_event (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) (s : Set (X × Y)) :
    OrdConnected ((fun π => π.real s) '' couplings μ ν) := by
  apply ordConnected_coupling_image
  intro π hp ρ hq r hr hr'
  have := coupling_probability hp
  have := coupling_probability hq
  exact lawMix_real π ρ s hr hr'

/-- For unbounded payoffs require integrability at every feasible law. -/
theorem ordConnected_coupling_integral {f : X × Y → ℝ}
    (hf : ∀ π ∈ couplings μ ν, Integrable f π) :
    OrdConnected ((fun π => ∫ z, f z ∂π) '' couplings μ ν) :=
  ordConnected_coupling_image fun π hp ρ hq _ hr hr' =>
    integral_lawMix (hf π hp) (hf ρ hq) hr hr'

end Econometrics.Identification
