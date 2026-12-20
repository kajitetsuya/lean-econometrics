module

public import Econometrics.Causal.RandomizedMarginals

/-! # Exact sharpness in an unrestricted randomized binary trial -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Econometrics.Identification
noncomputable section
namespace Econometrics.Causal.BinaryTrial

variable {Y T : Type*} [MeasurableSpace Y] (α : Measure Bool)

/-- Response observed under full compliance. -/
def factual (z : Bool × Y × Y) : Y := if z.1 then z.2.2 else z.2.1

theorem measurable_factual : Measurable (factual (Y := Y)) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)

/-- Independently sample treatment and the pair of potential outcomes. -/
def experiment (π : Measure (Y × Y)) : Measure (Bool × Y) :=
  (α.prod π).map (fun z => (z.1, factual z))

variable [IsProbabilityMeasure α]

theorem recover (π : Measure (Y × Y)) [IsProbabilityMeasure π]
    (a : Bool) (ha : α {a} ≠ 0) :
    observedArmLaw (experiment α π) a = if a then π.snd else π.fst := by
  have hp : (α.prod π) (Prod.fst ⁻¹' {a}) ≠ 0 := by
    rw [← Measure.fst_apply (measurableSet_singleton _), Measure.fst_prod]
    exact ha
  let f : Y × Y → Y := if a then Prod.snd else Prod.fst
  have hf : Measurable f := by
    cases a
    · exact measurable_fst
    · exact measurable_snd
  have hc : ConsistentInArm (α.prod π) Prod.fst a factual (fun z => f z.2) := by
    refine Filter.Eventually.of_forall fun z hz => ?_
    cases a <;> simp [factual, hz, f]
  have hi : IndepFun Prod.fst (fun z => f z.2) (α.prod π) :=
    indepFun_prod measurable_id hf
  have h := randomized_marginal (α.prod π) a measurable_fst measurable_factual
    (hf.comp measurable_snd) hc hi hp
  change (α.prod π).map (f ∘ Prod.snd) = observedArmLaw (experiment α π) a at h
  rw [← h, ← Measure.map_map hf measurable_snd, ← Measure.snd, Measure.snd_prod]
  cases a <;> rfl

omit [IsProbabilityMeasure α] in
/-- Replacing the latent pair with another coupling preserves the entire observed law. -/
theorem experiment_eq {π ρ : Measure (Y × Y)} [IsProbabilityMeasure π]
    [IsProbabilityMeasure ρ] (h₀ : π.fst = ρ.fst) (h₁ : π.snd = ρ.snd) :
    experiment α π = experiment α ρ := by
  ext s hs
  have hm : Measurable (fun z : Bool × Y × Y => (z.1, factual z)) :=
    measurable_fst.prodMk measurable_factual
  rw [experiment, experiment, Measure.map_apply hm hs, Measure.map_apply hm hs,
    Measure.prod_apply (hm hs), Measure.prod_apply (hm hs)]
  congr 1
  funext a
  have h : MeasurableSet (Prod.mk a ⁻¹' s) := measurable_prodMk_left hs
  cases a
  · exact (Measure.fst_apply h (ρ := π)).symm.trans
      ((congrArg (fun ν : Measure Y => ν (Prod.mk false ⁻¹' s)) h₀).trans (Measure.fst_apply h))
  · exact (Measure.snd_apply h (ρ := π)).symm.trans
      ((congrArg (fun ν : Measure Y => ν (Prod.mk true ⁻¹' s)) h₁).trans (Measure.snd_apply h))

/-- At a feasible table, every coupling of its arm laws is realized by the
same randomized design. Additional restrictions on latent pairs could shrink this set. -/
theorem identifiedSet_eq_couplings (π : Measure (Y × Y)) [IsProbabilityMeasure π]
    (hα : ∀ a, α {a} ≠ 0) (t : Measure (Y × Y) → T) :
    identifiedSet IsProbabilityMeasure (experiment α) t (experiment α π) =
      t '' couplings (observedArmLaw (experiment α π) false)
        (observedArmLaw (experiment α π) true) := by
  rw [recover α π false (hα false), recover α π true (hα true)]
  change _ = t '' couplings π.fst π.snd
  apply Subset.antisymm
  · intro b hb
    obtain ⟨ρ, hρ, ho, rfl⟩ := mem_identifiedSet.mp hb
    have h (a : Bool) := (recover α ρ a (hα a)).symm.trans
      ((congrArg (fun p => observedArmLaw p a) ho).trans (recover α π a (hα a)))
    exact ⟨ρ, ⟨h false, h true⟩, rfl⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    have := coupling_probability hρ
    exact mem_identifiedSet.mpr ⟨ρ, inferInstance, experiment_eq α hρ.1 hρ.2, rfl⟩

end Econometrics.Causal.BinaryTrial
