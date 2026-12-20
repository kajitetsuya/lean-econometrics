module

public import Econometrics.Causal.ObservedConditional
public import Econometrics.Causal.MeanSelection

/-! # Identification of average treatment contrasts by observed-law adjustment -/

@[expose] public section
open MeasureTheory Set Econometrics.Identification
noncomputable section
namespace Econometrics.Causal.MeanAdjustment

variable {Ω B D : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]
  [DecidableEq D] [MeasurableSingletonClass D] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → B} {A : Ω → D} {y v : Ω → ℝ} {a : D}

theorem propensity_version (hx : Measurable X) (ha : Measurable A)
    (hy : Measurable y) (a : D) :
    Version μ X (selected A a) (propensity (observed μ X A y) a) := by
  have hm : Measurable (treatment (B := B) (D := D)) := measurable_snd.comp measurable_fst
  exact conditional_pullback (x := covariate) ((hx.prodMk ha).prodMk hy)
    (measurable_fst.comp measurable_fst) (selected_measurable hm a) (selected_integrable ha a)

theorem numerator_version (hx : Measurable X) (ha : Measurable A)
    (hy : Measurable y) (hi : Integrable y μ) (a : D) :
    Version μ X (selected A a * y) (numerator (observed μ X A y) a) := by
  have hm : Measurable (treatment (B := B) (D := D)) := measurable_snd.comp measurable_fst
  exact conditional_pullback (x := covariate) (f := selected treatment a * Prod.snd)
    ((hx.prodMk ha).prodMk hy) (measurable_fst.comp measurable_fst)
    ((selected_measurable hm a).mul measurable_snd) (numerator_integrable ha a hi)

/-- Any two chosen versions agree with the same functions computed from the record law. -/
theorem versions_on_record (hx : Measurable X) (ha : Measurable A) (hy : Measurable y)
    (hi : Integrable y μ) {e b : B → ℝ}
    (he : Version μ X (selected A a) e) (hb : Version μ X (selected A a * y) b) :
    e =ᵐ[μ.map X] propensity (observed μ X A y) a ∧
    b / e =ᵐ[μ.map X] regression (observed μ X A y) a := by
  have h := he.unique (propensity_version hx ha hy a)
  exact ⟨h, (hb.unique (numerator_version hx ha hy hi a)).div h⟩

/-- Observationally equivalent populations, even on different latent spaces,
give the same propensity and response versions on the common covariate law. -/
theorem versions_agree {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsFiniteMeasure ν]
    {X' : Ω' → B} {A' : Ω' → D} {y' : Ω' → ℝ} {e b e' b' : B → ℝ}
    (hx : Measurable X) (ha : Measurable A) (hy : Measurable y) (hi : Integrable y μ)
    (hx' : Measurable X') (ha' : Measurable A') (hy' : Measurable y') (hi' : Integrable y' ν)
    (he : Version μ X (selected A a) e) (hb : Version μ X (selected A a * y) b)
    (he' : Version ν X' (selected A' a) e') (hb' : Version ν X' (selected A' a * y') b')
    (ho : observed μ X A y = observed ν X' A' y') :
    μ.map X = ν.map X' ∧ e =ᵐ[μ.map X] e' ∧ b / e =ᵐ[μ.map X] b' / e' := by
  have h : μ.map X = ν.map X' := by
    rw [← covariateLaw_observed hx ha hy, ho, covariateLaw_observed hx' ha' hy']
  have h₁ := versions_on_record hx ha hy hi he hb
  have h₂ := versions_on_record hx' ha' hy' hi' he' hb'
  rw [← h, ← ho] at h₂
  exact ⟨h, h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

theorem standardized_eq (hx : Measurable X) (ha : Measurable A) (hy : Measurable y)
    (hi : Integrable y μ) (hv : Integrable v μ)
    (hc : ConsistentInArm μ A a y v) (hm : MeanExchangeable μ X A v)
    (hp : ∀ᵐ x ∂μ.map X, 0 < propensity (observed μ X A y) a x) :
    standardized (observed μ X A y) a = ∫ ω, v ω ∂μ := by
  rw [standardized, covariateLaw_observed hx ha hy]
  exact (standardization hx ha hi hv hc hm (propensity_version hx ha hy a)
    (numerator_version hx ha hy hi a) hp).2

/-- Any verified propensity version can be used to establish overlap. -/
theorem standardized_of_version (hx : Measurable X) (ha : Measurable A) (hy : Measurable y)
    (hi : Integrable y μ) (hv : Integrable v μ)
    (hc : ConsistentInArm μ A a y v) (hm : MeanExchangeable μ X A v)
    {e : B → ℝ} (he : Version μ X (selected A a) e)
    (hp : ∀ᵐ x ∂μ.map X, 0 < e x) :
    standardized (observed μ X A y) a = ∫ ω, v ω ∂μ := by
  apply standardized_eq hx ha hy hi hv hc hm
  filter_upwards [hp, he.unique (propensity_version hx ha hy a)] with x h e' using e' ▸ h

/-- The admissible models vary both the population law and the potential responses.
Only the two arms being compared need overlap. -/
def admissible (X : Ω → B) (A : Ω → D) (y : Ω → ℝ) (a b : D)
    (m : Measure Ω × (D → Ω → ℝ)) : Prop :=
  IsProbabilityMeasure m.1 ∧ Integrable y m.1 ∧
  ∀ d ∈ ({a,b} : Set D), Integrable (m.2 d) m.1 ∧
    ConsistentInArm m.1 A d y (m.2 d) ∧ MeanExchangeable m.1 X A (m.2 d) ∧
    ∀ᵐ x ∂m.1.map X, 0 < propensity (observed m.1 X A y) d x

theorem pointIdentified_ate (hx : Measurable X) (ha : Measurable A) (hy : Measurable y)
    {b : D} (m : Measure Ω × (D → Ω → ℝ)) (h : admissible X A y a b m) :
    PointIdentified (admissible X A y a b)
      (fun n => observed n.1 X A y)
      (fun n => ∫ ω, n.2 b ω - n.2 a ω ∂n.1)
      (observed m.1 X A y) := by
  apply pointIdentified_of_constant
    (t := standardized (observed m.1 X A y) b - standardized (observed m.1 X A y) a) m h rfl
  rintro ⟨ν,V⟩ ⟨hν,hi,hv⟩ he
  change IsProbabilityMeasure ν at hν
  have aux (d : D) (hd : d ∈ ({a,b} : Set D)) :
      standardized (observed m.1 X A y) d = ∫ ω, V d ω ∂ν := by
    obtain ⟨i,c,u,p⟩ := hv d hd
    rw [← he]
    exact standardized_eq hx ha hy hi i c u p
  have h₀ : a ∈ ({a,b} : Set D) := by simp
  have h₁ : b ∈ ({a,b} : Set D) := by simp
  rw [aux b h₁, aux a h₀]
  exact integral_sub (hv b h₁).1 (hv a h₀).1

end Econometrics.Causal.MeanAdjustment
