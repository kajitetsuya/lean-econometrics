module

public import Econometrics.Causal.MeanAdjustment
public import Econometrics.Causal.RandomizedMarginals

/-! # Mean exchangeability and conditional response functions

For each arm the calculation uses its own potential outcome. Conditional
independence of the outcome distribution is unnecessary.
-/

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Econometrics.Causal.MeanAdjustment

variable {Ω B D : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]

/-- Equality of conditional first moments for one potential response. -/
def MeanExchangeable (μ : Measure Ω) (X : Ω → B) (A : Ω → D) (v : Ω → ℝ) : Prop :=
  μ[v | MeasurableSpace.comap (fun ω => (X ω, A ω)) (inferInstance : MeasurableSpace (B × D))] =ᵐ[μ]
    μ[v | MeasurableSpace.comap X ‹MeasurableSpace B›]

omit [MeasurableSpace Ω] in
private theorem covariate_le (X : Ω → B) (A : Ω → D) :
    MeasurableSpace.comap X ‹MeasurableSpace B› ≤
      MeasurableSpace.comap (fun ω => (X ω, A ω)) (inferInstance : MeasurableSpace (B × D)) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨Prod.fst ⁻¹' s, measurable_fst hs, rfl⟩

theorem of_covariates (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → B} {A : Ω → D}
    {g : B → ℝ} (hx : Measurable X) (ha : Measurable A) (hg : Measurable g) :
    MeanExchangeable μ X A (g ∘ X) := by
  unfold MeanExchangeable
  by_cases hi : Integrable (g ∘ X) μ
  · have h := measurable_in_covariates X hg
    rw [condExp_of_stronglyMeasurable (hx.prodMk ha).comap_le
      (h.mono (covariate_le X A)) hi, condExp_of_stronglyMeasurable hx.comap_le h hi]
  · rw [condExp_of_not_integrable hi, condExp_of_not_integrable hi]

variable [DecidableEq D] [MeasurableSingletonClass D]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → B} {A : Ω → D} {a : D}
  {y v : Ω → ℝ} {e b : B → ℝ}

theorem selected_measurable (ha : Measurable A) (a : D) : Measurable (selected A a) :=
  Measurable.ite (ha (measurableSet_singleton a)) measurable_const measurable_const

omit [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSingletonClass D] in
private theorem selected_bound (A : Ω → D) (a : D) (ω : Ω) : ‖selected A a ω‖ ≤ 1 := by
  unfold selected
  split <;> simp

theorem selected_integrable (ha : Measurable A) (a : D) : Integrable (selected A a) μ :=
  Integrable.of_bound (selected_measurable ha a).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (selected_bound A a))

omit [IsFiniteMeasure μ] in
theorem numerator_integrable (ha : Measurable A) (a : D) (hi : Integrable y μ) :
    Integrable (selected A a * y) μ :=
  hi.bdd_mul (selected_measurable ha a).aestronglyMeasurable
    (Filter.Eventually.of_forall (selected_bound A a))

theorem numerator_eq (hx : Measurable X) (ha : Measurable A)
    (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v) :
    μ[selected A a * y | MeasurableSpace.comap X ‹MeasurableSpace B›] =ᵐ[μ]
      μ[selected A a | MeasurableSpace.comap X ‹MeasurableSpace B›] * μ[v | MeasurableSpace.comap X ‹MeasurableSpace B›] := by
  have hL := (hx.prodMk ha).comap_le
  have hML := covariate_le X A
  have hs := measurable_in_covariates (g := selected (Prod.snd : B × D → D) a)
    (fun ω => (X ω, A ω)) (selected_measurable measurable_snd a)
  have he : selected A a * y =ᵐ[μ] selected A a * v := by
    filter_upwards [hc] with ω h
    by_cases h' : A ω = a
    · simp [selected, h', h h']
    · simp [selected, h']
  have hprod : μ[selected A a * v | (MeasurableSpace.comap (fun ω => (X ω, A ω)) (inferInstance : MeasurableSpace (B × D)))] =ᵐ[μ]
      selected A a * μ[v | MeasurableSpace.comap X ‹MeasurableSpace B›] :=
    (condExp_mul_of_stronglyMeasurable_left hs (numerator_integrable ha a hi) hi).trans
      (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) hm)
  have hint : Integrable (selected A a * μ[v | MeasurableSpace.comap X ‹MeasurableSpace B›]) μ :=
    numerator_integrable ha a integrable_condExp
  exact (condExp_congr_ae he).trans ((condExp_condExp_of_le hML hL).symm.trans
    ((condExp_congr_ae hprod).trans
      (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hint
        (selected_integrable ha a))))

/-- Positivity is needed only where the response is evaluated. -/
theorem response_eq_on {s : Set B} (hs : MeasurableSet s) (hx : Measurable X) (ha : Measurable A)
    (hy : Integrable y μ) (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v)
    (he : Version μ X (selected A a) e) (hb : Version μ X (selected A a * y) b)
    (hp : ∀ᵐ x ∂μ.map X, x ∈ s → 0 < e x) :
    (b / e) ∘ X =ᵐ[μ.restrict (X ⁻¹' s)] μ[v | MeasurableSpace.comap X ‹MeasurableSpace B›] := by
  apply (ae_restrict_iff' (hx hs)).mpr
  filter_upwards [he.condExp_eq hx (selected_integrable ha a),
    hb.condExp_eq hx (numerator_integrable ha a hy), numerator_eq hx ha hi hc hm,
    ae_of_ae_map hx.aemeasurable hp] with ω h₁ h₂ h₃ h₄ hω
  change (b ∘ X) ω / (e ∘ X) ω = _
  rw [h₂, h₃, Pi.mul_apply, ← h₁]
  exact mul_div_cancel_left₀ _ (ne_of_gt (h₄ hω))

/-- Subgroup standardization requires no support outside the subgroup. -/
theorem standardization_on {s : Set B} (hs : MeasurableSet s) (hx : Measurable X) (ha : Measurable A)
    (hy : Integrable y μ) (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v)
    (he : Version μ X (selected A a) e) (hb : Version μ X (selected A a * y) b)
    (hp : ∀ᵐ x ∂μ.map X, x ∈ s → 0 < e x) :
    IntegrableOn (b / e) s (μ.map X) ∧
      (∫ x in s, (b / e) x ∂μ.map X) = ∫ ω in X ⁻¹' s, v ω ∂μ := by
  have h := response_eq_on hs hx ha hy hi hc hm he hb hp
  have hme : Measurable (b / e) := hb.1.div he.1
  constructor
  · rw [IntegrableOn, Measure.restrict_map hx hs,
      integrable_map_measure hme.aestronglyMeasurable hx.aemeasurable]
    exact integrable_condExp.integrableOn.congr h.symm
  · rw [setIntegral_map hs hme.aestronglyMeasurable hx.aemeasurable]
    exact (integral_congr_ae h).trans (setIntegral_condExp hx.comap_le hi ⟨s,hs,rfl⟩)

theorem standardization (hx : Measurable X) (ha : Measurable A)
    (hy : Integrable y μ) (hi : Integrable v μ) (hc : ConsistentInArm μ A a y v)
    (hm : MeanExchangeable μ X A v)
    (he : Version μ X (selected A a) e) (hb : Version μ X (selected A a * y) b)
    (hp : ∀ᵐ x ∂μ.map X, 0 < e x) :
    Integrable (b / e) (μ.map X) ∧ (∫ x, (b / e) x ∂μ.map X) = ∫ ω, v ω ∂μ := by
  simpa [IntegrableOn] using standardization_on MeasurableSet.univ hx ha hy hi hc hm he hb
    (hp.mono fun _ h _ => h)

end Econometrics.Causal.MeanAdjustment
