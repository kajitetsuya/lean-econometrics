module

public import Econometrics.Inference.ModelComparison
public import Econometrics.Statistics.Testing.EliminationCoverage
public import Econometrics.Estimation.OptimalSet

/-! # From subset-wise studentization to model confidence sets

Hansen, Lunde and Nason (2011), pp. 459 and 465–467, Theorems 1 and 4.
The contrast family can change with the active set. Only the test at
the true optimum set needs a size bound. For mixed sets the sign of a
population contrast must identify a genuinely inferior model.
-/

@[expose] public section
open MeasureTheory Filter Econometrics.Estimation Econometrics.Statistics.MCS
open scoped Topology

namespace Econometrics.Inference.ModelComparison

/-- Local composition of HLN Theorems 1 and 4. The implication about
positive contrasts accommodates both average and ordered-pair contrasts.
Calibration is supplied separately, e.g. by nullCalibration for ties. -/
theorem modelConfidenceSet {I Ω B : Type*} [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M : Finset I) (hne : M.Nonempty) (risk : I → ℝ)
    {J : Finset I → Type*} [∀ S, Fintype (J S)]
    (X se : ∀ S, ℕ → Ω → J S → ℝ) (θ σ : ∀ S, J S → ℝ)
    (Z : ∀ S, B → J S → ℝ) (c : Finset I → ℝ)
    (e : ℕ → Ω → Finset I → I) (he : ∀ n ω S, S.Nonempty → e n ω S ∈ S)
    (inputs : ∀ S ∈ mixed (optimalSet M risk) M, Inputs μ ν (X S) (se S) (θ S) (σ S) (Z S))
    (pos : ∀ S ∈ mixed (optimalSet M risk) M, ∃ i, 0 < θ S i)
    (choice : ∀ S ∈ mixed (optimalSet M risk) M, ∃ j : ℕ → Ω → J S,
      (∀ n ω i, score (X S) (se S) n ω i ≤ score (X S) (se S) n ω (j n ω)) ∧
      (∀ n ω, 0 < θ S (j n ω) → e n ω S ∉ optimalSet M risk))
    {α : ℝ} (size : ∀ b > α, ∀ᶠ n in atTop,
      μ.real (reject (X (optimalSet M risk)) (se (optimalSet M risk)) (c (optimalSet M risk)) n) < b) :
    let A := fun n ω =>
      survivors (fun S => ω ∈ reject (X S) (se S) (c S) n) (e n ω) (he n ω) M
    1 - α ≤ liminf (fun n => μ.real {ω | optimalSet M risk ⊆ A n ω}) atTop ∧
      Tendsto (fun n => μ.real {ω | ¬ A n ω ⊆ optimalSet M risk}) atTop (𝓝 0) := by
  refine consistency (Ω := fun _ => Ω) (fun _ => μ)
    (fun n ω S => ω ∈ reject (X S) (se S) (c S) n) e he (optimalSet_nonempty risk hne)
    (fun _ hi => (mem_optimalSet.mp hi).1) size ?_ ?_
  · exact fun S hs => miss (inputs S hs) (pos S hs) (c S)
  intro S hs
  obtain ⟨j, hmax, hbad⟩ := choice S hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (elimination (inputs S hs) (pos S hs) j hmax) (fun _ => measureReal_nonneg) ?_
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun ω hw => le_of_not_gt fun hp => hbad n ω hp hw

end Econometrics.Inference.ModelComparison
