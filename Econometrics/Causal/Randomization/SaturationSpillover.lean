module

public import Econometrics.Causal.Randomization.SaturationDesign
public import Mathlib.MeasureTheory.Integral.Average
import Econometrics.Statistics.Sampling.InverseProbability
import Mathlib.Tactic.Ring

/-!
# Untreated spillovers under randomized saturation

The outcome of a unit depends on the allocation within its own group. The
strategy-specific untreated mean averages over the allocations conditional on
the unit being untreated. Groups receive equal weights in the final contrast.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Econometrics.Causal.Saturation.Design

variable {G S : Type*} {U : G → Type*} [Fintype G] [Fintype S]
  [∀ g, Fintype (U g)] [MeasurableSpace S] [MeasurableSingletonClass S]

abbrev Responses (U : G → Type*) := ∀ g, U g → (U g → Bool) → ℝ

variable (d : Design G S U)

/-- Strategy availability and a nonzero control count are sufficient for
untreated overlap. The count may be zero. -/
def UntreatedOverlap (s : S) : Prop :=
  0 < Fintype.card G ∧
    ∀ g, 0 < d.strategyLaw {a | a g = s} ∧ d.treatedCount g s < Fintype.card (U g)

theorem law_untreatedExposure_pos {s : S} (h : d.UntreatedOverlap s)
    (g : G) (i : U g) : 0 < d.law (untreatedExposure g s i) := by
  rw [d.law_untreatedExposure g s i]
  apply ENNReal.mul_pos (h.2 g).1.ne'
  have hn : (0 : ℝ≥0∞) < ↑(Fintype.card (U g) - d.treatedCount g s) := by
    exact_mod_cast Nat.sub_pos_of_lt (h.2 g).2
  exact (ENNReal.div_pos hn.ne' (ENNReal.natCast_ne_top _)).ne'

private theorem setIntegral_untreatedExposure (y : Responses U) (s : S) (g : G) (i : U g) :
    (∫ a in untreatedExposure g s i, y g i (a.2 g) ∂d.law) =
      d.strategyLaw.real {a | a g = s} *
        ∫ z in {z | z i = false}, y g i z ∂(withinLaw (d.treatedCount g s)) := by
  let A : Set (G → S) := {a | a g = s}
  let B : Set (U g → Bool) := {z | z i = false}
  let e (z : ∀ h, U h → Bool) := z g
  let T := e ⁻¹' B
  have hA : MeasurableSet A := (Set.toFinite _).measurableSet
  have hB : MeasurableSet B := (Set.toFinite _).measurableSet
  have hT : MeasurableSet T := (measurable_pi_apply g) hB
  have hInt : Integrable (fun a : Profile G S U => y g i (a.2 g)) d.law := .of_finite
  change (∫ a in A ×ˢ T, y g i (a.2 g) ∂(d.strategyLaw ⊗ₘ d.allocationKernel)) =
    d.strategyLaw.real A * ∫ z in B, y g i z ∂(withinLaw (d.treatedCount g s))
  rw [Measure.setIntegral_compProd hA hT hInt.integrableOn]
  rw [← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_congr_fun hA
  intro a ha
  have hs : a g = s := ha
  have hm : MeasurePreserving e (d.allocationKernel a)
      (withinLaw (d.treatedCount g s)) := hs ▸ d.allocation_preserving a g
  change (∫ z in T, y g i (e z) ∂(d.allocationKernel a)) =
    ∫ z in B, y g i z ∂(withinLaw (d.treatedCount g s))
  rw [← integral_indicator hT, ← integral_indicator hB]
  have he : T.indicator (fun z => y g i (z g)) = B.indicator (y g i) ∘ e := rfl
  rw [he]
  rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable).symm

private theorem law_real_untreatedExposure (s : S) (g : G) (i : U g) :
    d.law.real (untreatedExposure g s i) =
      d.strategyLaw.real {a | a g = s} *
        (withinLaw (d.treatedCount g s)).real {z | z i = false} := by
  rw [measureReal_def, d.law_untreatedExposure, ← withinLaw_untreated (d.treatedCount g s)
    (d.count_le g s) i, ENNReal.toReal_mul]
  rfl

/-- Expected response to the randomized allocation under strategy `s`
conditional on the unit being untreated. -/
noncomputable def untreatedMean (y : Responses U) (s : S) (g : G) (i : U g) : ℝ :=
  ⨍ z in {z | z i = false}, y g i z ∂(withinLaw (d.treatedCount g s))

/-- The group-equal-weight untreated mean under a strategy. -/
noncomputable def strategyMean (y : Responses U) (s : S) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g, (Fintype.card (U g) : ℝ)⁻¹ * ∑ i, d.untreatedMean y s g i

/-- The unit outcome is read only on its realized strategy-and-untreated event. -/
noncomputable def untreatedScore (y : Responses U) (s : S) (g : G) (i : U g) :
    Profile G S U → ℝ :=
  (untreatedExposure g s i).indicator
    (fun a => (d.law.real (untreatedExposure g s i))⁻¹ * y g i (a.2 g))

theorem integral_untreatedScore (y : Responses U) {s : S} (h : d.UntreatedOverlap s) (g : G) (i : U g) :
    (∫ a, d.untreatedScore y s g i a ∂d.law) = d.untreatedMean y s g i := by
  unfold untreatedScore untreatedMean
  rw [Econometrics.Statistics.integral_invProbabilityIndicator_eq_setAverage
    (measurableSet_untreatedExposure g s i), setAverage_eq, setAverage_eq,
    smul_eq_mul, smul_eq_mul, d.setIntegral_untreatedExposure, d.law_real_untreatedExposure]
  have hp := (h.2 g).1.ne'
  have hfinite := measure_ne_top d.strategyLaw {a | a g = s}
  have hr : d.strategyLaw.real {a | a g = s} ≠ 0 :=
    (measureReal_ne_zero_iff hfinite).mpr hp
  generalize hA : d.strategyLaw.real {a | a g = s} = p at hr ⊢
  generalize (withinLaw (d.treatedCount g s)).real {z | z i = false} = q
  generalize (∫ z in {z | z i = false}, y g i z ∂(withinLaw (d.treatedCount g s))) = t
  rw [mul_inv]
  calc
    _ = (p⁻¹ * p) * (q⁻¹ * t) := by ring
    _ = q⁻¹ * t := by rw [inv_mul_cancel₀ hr, one_mul]

/-- Group-equal-weight Horvitz–Thompson mean for the untreated exposure. -/
noncomputable def strategyEstimate (y : Responses U) (s : S) (a : Profile G S U) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g, (Fintype.card (U g) : ℝ)⁻¹ * ∑ i, d.untreatedScore y s g i a

theorem integral_strategyEstimate (y : Responses U) {s : S} (h : d.UntreatedOverlap s) :
    (∫ a, d.strategyEstimate y s a ∂d.law) = d.strategyMean y s := by
  unfold strategyEstimate strategyMean
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  simp_rw [d.integral_untreatedScore y h]

noncomputable def indirectEffect (y : Responses U) (low high : S) : ℝ :=
  d.strategyMean y high - d.strategyMean y low

noncomputable def indirectEstimate (y : Responses U) (low high : S) (a : Profile G S U) : ℝ :=
  d.strategyEstimate y high a - d.strategyEstimate y low a

/-- The two-stage design identifies the indirect contrast and its observed
Horvitz–Thompson estimator is design-unbiased. -/
theorem integral_indirectEstimate (y : Responses U) {low high : S}
    (hl : d.UntreatedOverlap low) (hh : d.UntreatedOverlap high) :
    (∫ a, d.indirectEstimate y low high a ∂d.law) = d.indirectEffect y low high := by
  unfold indirectEstimate indirectEffect
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    d.integral_strategyEstimate y hh, d.integral_strategyEstimate y hl]

end Econometrics.Causal.Saturation.Design
