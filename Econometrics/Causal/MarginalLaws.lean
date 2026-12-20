module

public import Econometrics.Causal.PotentialOutcomes
public import Econometrics.Identification.Couplings
public import Mathlib.Probability.CDF

/-! # Laws of potential outcomes

An intervention selects a response on the state space. Its distribution is a pushforward
of the state law. The order in a pair is baseline first, alternative second.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory Econometrics.Identification
noncomputable section
namespace Econometrics.Causal

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure Ω)

/-- Law of the response under a fixed intervention. -/
def potentialOutcomeLaw (y : Ω → Y) : Measure Y := μ.map y

/-- Joint law retains the common state of both potential outcomes. -/
def jointPotentialOutcomeLaw (y₀ : Ω → Y) (y₁ : Ω → Z) : Measure (Y × Z) :=
  μ.map fun ω => (y₀ ω, y₁ ω)

theorem potentialOutcomeLaw_probability [IsProbabilityMeasure μ] {y : Ω → Y}
    (hy : Measurable y) : IsProbabilityMeasure (potentialOutcomeLaw μ y) :=
  (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance

theorem potentialOutcomeLaw_real {y : Ω → Y} (hy : Measurable y)
    {s : Set Y} (hs : MeasurableSet s) :
    (potentialOutcomeLaw μ y).real s = μ.real (y ⁻¹' s) :=
  map_measureReal_apply hy hs

/-- Real outcomes use Mathlib's right-continuous CDF. -/
def potentialOutcomeCDF (y : Ω → ℝ) (x : ℝ) := cdf (potentialOutcomeLaw μ y) x

theorem potentialOutcomeCDF_eq [IsProbabilityMeasure μ] {y : Ω → ℝ} (hy : Measurable y)
    (x : ℝ) : potentialOutcomeCDF μ y x = μ.real {ω | y ω ≤ x} := by
  have := potentialOutcomeLaw_probability μ hy
  rw [potentialOutcomeCDF, cdf_eq_real, potentialOutcomeLaw_real μ hy measurableSet_Iic]
  rfl

/-- The marginal restrictions are necessary for every pair of responses. -/
theorem jointPotentialOutcomeLaw_mem {y₀ : Ω → Y} {y₁ : Ω → Z}
    (h₀ : Measurable y₀) (h₁ : Measurable y₁) :
    jointPotentialOutcomeLaw μ y₀ y₁ ∈
      couplings (potentialOutcomeLaw μ y₀) (potentialOutcomeLaw μ y₁) :=
  ⟨Measure.fst_map_prodMk h₀ h₁, Measure.snd_map_prodMk h₀ h₁⟩

/-- With an unrestricted state space, the two projections realize any joint law.
This does not assert realization in a given structural model. -/
theorem jointPotentialOutcomeLaw_projections (π : Measure (Y × Z)) :
    jointPotentialOutcomeLaw π Prod.fst Prod.snd = π := Measure.map_id

namespace PotentialOutcomes

variable {I A D : Type*} (p : PotentialOutcomes I A D Ω Y)

/-- Assignment induces receipt endogenously. -/
def assignmentResponse (a : I → A) (i : I) (ω : Ω) : Y := p.outcomeUnderAssignment a ω i

/-- A joint intervention fixes receipt separately. -/
def jointResponse (a : I → A) (d : I → D) (i : I) (ω : Ω) : Y :=
  p.outcomeUnderAssignmentTreatment a d ω i

/-- Fixed receipt reproduces the assignment law if the assignment induces that
receipt profile almost surely. No restriction on interference is needed. -/
theorem assignment_law_eq_joint (a : I → A) (d : I → D) (i : I)
    (h : ∀ᵐ ω ∂μ, p.treatmentUnderAssignment a ω = d) :
    potentialOutcomeLaw μ (p.assignmentResponse a i) =
      potentialOutcomeLaw μ (p.jointResponse a d i) := by
  apply Measure.map_congr
  filter_upwards [h] with ω hw
  simp only [assignmentResponse, jointResponse, outcomeUnderAssignment, hw]

end PotentialOutcomes
end Econometrics.Causal
