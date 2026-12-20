module

public import Econometrics.Statistics.Sampling.VaryingOrder
import Mathlib.Probability.ProductMeasure

/-! # Distributional limits with row-specific experiments

Lift each row to its own coordinate on the product of the row laws. This
preserves within-row dependence. The product only serves to apply Mathlib's
fixed-space perturbation theorem. No joint law across rows is needed as input.
-/

@[expose] public section
open Filter MeasureTheory
open scoped Topology

namespace Econometrics.Statistics

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' E : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [BorelSpace E] in
private theorem map_coordinate {X : (n : ℕ) → Ω n → E} {n : ℕ}
    (hm : AEMeasurable (X n) (μ n)) :
    (Measure.infinitePi μ).map (fun ω => X n (ω n)) = (μ n).map (X n) := by
  have hp := measurePreserving_eval_infinitePi μ n
  have hx : AEMeasurable (X n) ((Measure.infinitePi μ).map (Function.eval n)) := by
    rw [hp.map_eq]
    exact hm
  exact (AEMeasurable.map_map_of_aemeasurable hx hp.measurable.aemeasurable).symm.trans
    (congrArg (fun P : Measure (Ω n) => P.map (X n)) hp.map_eq)

set_option backward.isDefEq.respectTransparency.types false in
/-- A negligible difference preserves a limit in law for statistics
defined on a different probability space in each row. -/
theorem tendstoInDistribution_of_negligibleAlong [SecondCountableTopology E]
    {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hx : TendstoInDistribution X atTop Z μ ν)
    (hy : ∀ n, AEMeasurable (Y n) (μ n))
    (hd : NegligibleAlong μ (fun n ω => Y n ω - X n ω)) :
    TendstoInDistribution Y atTop Z μ ν := by
  let P := Measure.infinitePi μ
  let U (n : ℕ) (ω : ∀ n, Ω n) := X n (ω n)
  let V (n : ℕ) (ω : ∀ n, Ω n) := Y n (ω n)
  have hU : TendstoInDistribution U atTop Z (fun _ => P) ν := by
    refine ⟨fun i => (hx.forall_aemeasurable i).comp_quasiMeasurePreserving
      (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving, hx.aemeasurable_limit, ?_⟩
    convert! hx.tendsto using 2 with n
    apply Subtype.ext
    exact map_coordinate (X := X) (hx.forall_aemeasurable n)
  have hD : TendstoInMeasure P (V - U) atTop 0 := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε he => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd ε he)
      (fun _ => measureReal_nonneg) ?_
    intro n
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((measurePreserving_eval_infinitePi μ n).measure_preimage_le
        {ω | ε ≤ ‖Y n ω - X n ω‖})
  have hV := tendstoInDistribution_of_tendstoInMeasure_sub V Z hU hD
    (fun i => (hy i).comp_quasiMeasurePreserving
      (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving)
  refine ⟨hy, hx.aemeasurable_limit, ?_⟩
  convert! hV.tendsto using 2 with n
  apply Subtype.ext
  exact (map_coordinate (X := Y) (hy n)).symm

end Econometrics.Statistics
