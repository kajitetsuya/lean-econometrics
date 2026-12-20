module

import Econometrics.Statistics.Sampling.Network
import Mathlib.Tactic.NormNum

open Econometrics.Statistics.Network MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Econometrics.Examples

local notation "Labels" => Fin 3 → Fin 3 → Bool

local instance : MeasurableSpace Labels := ⊤
local instance : DiscreteMeasurableSpace Labels := ⟨fun _ => trivial⟩

private def completeLabels : Labels := fun i j => decide (i ≠ j)

/-- The observed network is the complete graph. All labeled triple
restrictions are complete, and every relabeling leaves the graph unchanged. -/
private def complete : MotifExperiment 3 (Fin 4) Unit Unit Labels where
  graph := id
  relabel _ := id
  observe _ _ := completeLabels
  observe_measurable _ := measurable_const
  relabel_measurable _ := measurable_id
  observe_relabel _ _ _ := rfl

private def firstTriple : Fin 3 ↪ Fin 4 :=
  ⟨Fin.castSucc, Fin.castSucc_injective 3⟩

private def hasEdge (labels : Labels) : ℝ := if labels 0 1 then 1 else 0

private def inducedEdge (labels : Labels) : ℝ :=
  if labels 0 1 && !(labels 0 2) && !(labels 1 2) then 1 else 0

private def hasTriangle (labels : Labels) : ℝ :=
  if labels 0 1 && labels 0 2 && labels 1 2 then 1 else 0

private theorem mean_complete_count (hit : Labels → ℝ) :
    (∫ ω, complete.count hit ω ∂(Measure.dirac ())) = hit completeLabels := by
  have hLaw : (Measure.dirac ()).map (complete.observe firstTriple ∘ complete.graph) =
      Measure.dirac completeLabels := by
    have hm : Measurable complete.graph := measurable_id
    exact Measure.map_dirac' ((complete.observe_measurable firstTriple).comp hm) ()
  have hInt : Integrable hit ((Measure.dirac ()).map
      (complete.observe firstTriple ∘ complete.graph)) := by
    rw [hLaw]
    exact integrable_dirac (f := hit) (by simp)
  rw [complete.integral_count measurable_id (fun _ => rfl) firstTriple hit hInt, hLaw]
  exact integral_dirac _ _

/-- An edge can be present without inducing an isolated edge in the triple. -/
example :
    (∫ ω, complete.count hasEdge ω ∂(Measure.dirac ())) = 1 ∧
    (∫ ω, complete.count inducedEdge ω ∂(Measure.dirac ())) = 0 ∧
    (∫ ω, complete.count hasTriangle ω ∂(Measure.dirac ())) = 1 := by
  simp only [mean_complete_count]
  norm_num [hasEdge, inducedEdge, hasTriangle, completeLabels]

private def e : Finset (Fin 4) := {0, 1}
private def f : Finset (Fin 4) := {1, 2}
private def g : Finset (Fin 4) := {2, 3}

/-- The fixed edge has four shared-node neighbors and one disjoint neighbor. -/
example :
    ({d ∈ dyads (V := Fin 4) | (e ∩ d).card = 1}).card = 4 ∧
    ({d ∈ dyads (V := Fin 4) | Disjoint e d}).card = 1 := by
  have he : e ∈ dyads (V := Fin 4) := by decide
  constructor
  · exact card_shared_dyads (n := 2) (by decide) he
  · have h := card_disjoint_dyads he
    norm_num at h
    exact h

example : (e ∩ f).card = 1 ∧ Disjoint e g := by decide

section GaussianDyads

private abbrev Effects := Fin 4 ⊕ Finset (Fin 4)
private noncomputable def effectsLaw : Measure (Effects → ℝ) :=
  Measure.pi (fun _ : Effects => gaussianReal 0 1)

private instance : IsProbabilityMeasure effectsLaw := by unfold effectsLaw; infer_instance

private def effects (p : Effects) (ω : Effects → ℝ) := ω p

/-- Independent unit-variance node and edge effects give different covariances
for equal, incident, and disjoint edges. Their six-dyad mean has variance 7/6. -/
example :
    cov[additiveDyad effects e, additiveDyad effects e; effectsLaw] = 3 ∧
    cov[additiveDyad effects e, additiveDyad effects f; effectsLaw] = 1 ∧
    cov[additiveDyad effects e, additiveDyad effects g; effectsLaw] = 0 ∧
    Var[dyadMean (additiveDyad effects); effectsLaw] = 7/6 := by
  have hLaw (p : Effects) : HasLaw (effects p) (gaussianReal 0 1) effectsLaw :=
    ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval _ p).map_eq⟩
  have hInd : iIndepFun effects effectsLaw :=
    iIndepFun_pi (X := fun _ : Effects => id) (fun _ => measurable_id.aemeasurable)
  have hLp (p : Effects) : MemLp (effects p) 2 effectsLaw := (hLaw p).memLp (memLp_id_gaussianReal 2)
  have hVar (p : Effects) : Var[effects p; effectsLaw] = 1 := by
    rw [(hLaw p).variance_eq, variance_id_gaussianReal]
    norm_num
  have hCov := covariance_additiveDyad effects hInd hLp 1 1
    (fun p => hVar (.inl p)) (fun p => hVar (.inr p))
  have hMean := variance_additiveDyadMean (n := 2) (by decide : Fintype.card (Fin 4) = 2+2)
    effects hInd hLp 1 1 (fun p => hVar (.inl p)) (fun p => hVar (.inr p))
  have h₁ : (e ∩ e).card = 2 := by decide
  have h₂ : (e ∩ f).card = 1 := by decide
  have h₃ : (e ∩ g).card = 0 := by decide
  have h₄ : e ≠ f := by decide
  have h₅ : e ≠ g := by decide
  rw [hCov,hCov,hCov,hMean,h₁,h₂,h₃]
  norm_num [h₄,h₅,show Nat.choose 4 2 = 6 by decide]

end GaussianDyads

end Econometrics.Examples
