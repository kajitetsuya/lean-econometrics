module

import Econometrics.Inference.LogitLikelihoodRatio
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open Econometrics.Inference.BinaryLogit Econometrics.Statistics

namespace SlopeLikelihoodRatioClient

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → Record}

/-- Both fits actually maximize the corresponding criterion on the common index box. -/
example (n : ℕ) (z : Ω) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    criterion Z n z (a, 0) ≤ criterion Z n z (restrictedFit 1 Z n z) ∧
      criterion Z n z (restrictedFit 1 Z n z) ≤ criterion Z n z (fit 1 Z n z) :=
  ⟨restrictedFit_maximizes (by norm_num) Z n z a ha,
    fit_maximizes (by norm_num) Z n z (restrictedFit_feasible (by norm_num) Z n z)⟩

example (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hm : ∀ i, Measurable (Z i)) :
    TendstoInDistribution (slopeLikelihoodRatio 1 Z) atTop id (fun _ ↦ μ) (centralChiSquare 1) :=
  slopeLikelihoodRatio_chiSquare (by norm_num) hi hLaw hm

example : centralChiSquare 0 = Measure.dirac 0 :=
  centralChiSquare_zero

example (hi : iIndepFun Z μ) (hLaw : ∀ i, HasLaw (Z i) benchmarkLaw μ)
    (hm : ∀ i, Measurable (Z i)) {c : ℝ} (hc : 0 < c)
    (reject : ℕ → ℝ → Set Ω)
    (hzero : ∀ n, reject n 0 = {z | c < slopeLikelihoodRatio 1 Z n z}) :
    Tendsto (fun n ↦ μ.real {z | (0 : ℝ) ∈ invertTests (reject n) z}) atTop
      (𝓝 (1 - (centralChiSquare 1).real (Set.Ioi c))) :=
  slopeLikelihoodRatio_inversion_at_zero (by norm_num) hi hLaw hm hc rfl reject hzero

private noncomputable def sampleLaw : Measure (ℕ → Record) :=
  Measure.infinitePi (fun _ : ℕ ↦ benchmarkLaw)

private instance : IsProbabilityMeasure sampleLaw := by unfold sampleLaw; infer_instance

private def record (i : ℕ) (z : ℕ → Record) : Record := z i

/-- The fit and its zero-slope restriction are evaluated on the actual sequence
of independent four-cell draws. -/
example : TendstoInDistribution (slopeLikelihoodRatio 1 record) atTop id
    (fun _ ↦ sampleLaw) (centralChiSquare 1) := by
  have hm (i : ℕ) : Measurable (record i) := measurable_pi_apply i
  have hInd : iIndepFun record sampleLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ benchmarkLaw)
      (X := fun _ : ℕ ↦ (id : Record → Record)) (fun _ ↦ measurable_id)
  have hLaw (i : ℕ) : HasLaw (record i) benchmarkLaw sampleLaw :=
    ⟨(hm i).aemeasurable, (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ benchmarkLaw) i).map_eq⟩
  exact slopeLikelihoodRatio_chiSquare (by norm_num) hInd hLaw hm

end SlopeLikelihoodRatioClient
