module

public import Econometrics.Causal.MarginalLaws
public import Mathlib.Probability.ConditionalProbability

/-! # Distributional treatment effects

The baseline response comes first. Subgroup events live on the original state space.
Strict gains, losses and ties require no moments. Expectations require integrability
of the actual payoff on the subgroup, even when the marginal means do not exist.
-/

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Econometrics.Causal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (y₀ y₁ : Ω → ℝ)

/-- Alternative minus baseline in the same state. -/
def individualTreatmentEffect (ω : Ω) : ℝ := y₁ ω - y₀ ω

/-- Population distribution of gains. -/
def treatmentEffectLaw : Measure ℝ := μ.map (individualTreatmentEffect y₀ y₁)

theorem treatmentEffectLaw_eq_map_joint (h₀ : Measurable y₀) (h₁ : Measurable y₁) :
    treatmentEffectLaw μ y₀ y₁ =
      (jointPotentialOutcomeLaw μ y₀ y₁).map (fun z => z.2 - z.1) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.2 - z.1) := measurable_snd.sub measurable_fst
  rw [jointPotentialOutcomeLaw, Measure.map_map hm
    (h₀.prodMk h₁)]
  rfl

variable (A : Set Ω)

/-- Unnormalized payoff. Only the payoff on A needs to be integrable. -/
def treatmentEffectFunctional (f : ℝ → ℝ)
    (_hi : IntegrableOn (fun ω => f (individualTreatmentEffect y₀ y₁ ω)) A μ) : ℝ :=
  ∫ ω in A, f (individualTreatmentEffect y₀ y₁ ω) ∂μ

theorem treatmentEffectFunctional_eq_integral (f : ℝ → ℝ) (hf : Measurable f)
    (h₀ : Measurable y₀) (h₁ : Measurable y₁)
    (hi : IntegrableOn (fun ω => f (individualTreatmentEffect y₀ y₁ ω)) A μ) :
    treatmentEffectFunctional μ y₀ y₁ A f hi =
      ∫ x, f x ∂treatmentEffectLaw (μ.restrict A) y₀ y₁ := by
  have hm : Measurable (individualTreatmentEffect y₀ y₁) := h₁.sub h₀
  rw [treatmentEffectLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rfl


/-- Conditional mean gain. -/
def averageTreatmentEffectOn (_hA : MeasurableSet A ∧ 0 < μ.real A)
    (hi : IntegrableOn (individualTreatmentEffect y₀ y₁) A μ) : ℝ :=
  treatmentEffectFunctional μ y₀ y₁ A id hi / μ.real A

/-- Share of strict winners among members of A. -/
def probabilityOfBenefitOn (_hA : MeasurableSet A ∧ 0 < μ.real A) : ℝ :=
  μ.real (A ∩ {ω | y₀ ω < y₁ ω}) / μ.real A

/-- Share of strict losers among members of A. -/
def probabilityOfHarmOn (_hA : MeasurableSet A ∧ 0 < μ.real A) : ℝ :=
  μ.real (A ∩ {ω | y₁ ω < y₀ ω}) / μ.real A

/-- Share of ties among members of A. -/
def probabilityOfNoEffectOn (_hA : MeasurableSet A ∧ 0 < μ.real A) : ℝ :=
  μ.real (A ∩ {ω | y₁ ω = y₀ ω}) / μ.real A

variable (hA : MeasurableSet A ∧ 0 < μ.real A)

theorem benefit_harm_noEffect [IsFiniteMeasure μ] (h₀ : Measurable y₀) (h₁ : Measurable y₁) :
    probabilityOfBenefitOn μ y₀ y₁ A hA + probabilityOfHarmOn μ y₀ y₁ A hA +
      probabilityOfNoEffectOn μ y₀ y₁ A hA = 1 := by
  let B := A ∩ {ω | y₀ ω < y₁ ω}
  let H := A ∩ {ω | y₁ ω < y₀ ω}
  let N := A ∩ {ω | y₁ ω = y₀ ω}
  have hd : Disjoint B H := by
    apply disjoint_left.mpr
    intro ω hb hh
    exact lt_asymm (show y₀ ω < y₁ ω from hb.2) hh.2
  have hn : Disjoint (B ∪ H) N := by
    apply disjoint_left.mpr
    rintro ω (hb | hh) he
    · exact (show y₀ ω < y₁ ω from hb.2).ne (Eq.symm he.2)
    · exact (show y₁ ω < y₀ ω from hh.2).ne he.2
  have he : B ∪ H ∪ N = A := by
    ext ω
    simp only [B, H, N, mem_union, mem_inter_iff, mem_ofPred_eq]
    grind
  have hm : MeasurableSet H := hA.1.inter (measurableSet_lt h₁ h₀)
  have ht : MeasurableSet N := hA.1.inter (measurableSet_eq_fun h₁ h₀)
  unfold probabilityOfBenefitOn probabilityOfHarmOn probabilityOfNoEffectOn
  rw [← add_div, ← add_div, ← measureReal_union hd hm (measure_ne_top μ B) (measure_ne_top μ H),
    ← measureReal_union hn ht (measure_ne_top μ _) (measure_ne_top μ N),
    he, div_self hA.2.ne']

include hA in
/-- A non-null subgroup and measurable responses give a probability law on gains. -/
theorem conditional_gain_probability [IsFiniteMeasure μ]
    (h₀ : Measurable y₀) (h₁ : Measurable y₁) :
    IsProbabilityMeasure (treatmentEffectLaw (ProbabilityTheory.cond μ A) y₀ y₁) := by
  have hn : μ A ≠ 0 := fun hz => hA.2.ne' ((measureReal_eq_zero_iff (measure_ne_top μ A)).mpr hz)
  have := ProbabilityTheory.cond_isProbabilityMeasure hn
  exact potentialOutcomeLaw_probability _ (y := individualTreatmentEffect y₀ y₁) (h₁.sub h₀)

include hA in
/-- Event probabilities under the gain law of a selected population. -/
theorem conditional_gain_event (h₀ : Measurable y₀) (h₁ : Measurable y₁)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (treatmentEffectLaw (ProbabilityTheory.cond μ A) y₀ y₁).real s =
      μ.real (A ∩ (individualTreatmentEffect y₀ y₁ ⁻¹' s)) / μ.real A := by
  have hg : Measurable (individualTreatmentEffect y₀ y₁) := h₁.sub h₀
  rw [treatmentEffectLaw, map_measureReal_apply hg hs, measureReal_def,
    ProbabilityTheory.cond_apply hA.1, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]
  rfl

theorem benefit_eq_conditional_gain (h₀ : Measurable y₀) (h₁ : Measurable y₁) :
    probabilityOfBenefitOn μ y₀ y₁ A hA =
      (treatmentEffectLaw (ProbabilityTheory.cond μ A) y₀ y₁).real (Ioi 0) := by
  rw [conditional_gain_event μ y₀ y₁ A hA h₀ h₁ measurableSet_Ioi]
  have he : individualTreatmentEffect y₀ y₁ ⁻¹' Ioi 0 = {ω | y₀ ω < y₁ ω} := by
    ext; simp [individualTreatmentEffect]
  rw [he]; rfl

theorem harm_eq_conditional_gain (h₀ : Measurable y₀) (h₁ : Measurable y₁) :
    probabilityOfHarmOn μ y₀ y₁ A hA =
      (treatmentEffectLaw (ProbabilityTheory.cond μ A) y₀ y₁).real (Iio 0) := by
  rw [conditional_gain_event μ y₀ y₁ A hA h₀ h₁ measurableSet_Iio]
  have he : individualTreatmentEffect y₀ y₁ ⁻¹' Iio 0 = {ω | y₁ ω < y₀ ω} := by
    ext; simp [individualTreatmentEffect]
  rw [he]; rfl

theorem average_eq_conditional_gain (h₀ : Measurable y₀) (h₁ : Measurable y₁)
    (hi : IntegrableOn (individualTreatmentEffect y₀ y₁) A μ) :
    averageTreatmentEffectOn μ y₀ y₁ A hA hi =
      ∫ x, x ∂treatmentEffectLaw (ProbabilityTheory.cond μ A) y₀ y₁ := by
  have hg : Measurable (individualTreatmentEffect y₀ y₁) := h₁.sub h₀
  rw [treatmentEffectLaw, integral_map hg.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    averageTreatmentEffectOn, div_eq_mul_inv, mul_comm]
  rfl

/-- Marginal means suffice for the population mean gain. -/
theorem average_univ_eq_marginal_means [IsProbabilityMeasure μ] (h₀ : Measurable y₀) (h₁ : Measurable y₁)
    (i₀ : Integrable y₀ μ) (i₁ : Integrable y₁ μ) :
    averageTreatmentEffectOn μ y₀ y₁ univ ⟨MeasurableSet.univ, measureReal_univ_pos⟩
      (i₁.sub i₀).integrableOn =
      (∫ x, x ∂potentialOutcomeLaw μ y₁) - (∫ x, x ∂potentialOutcomeLaw μ y₀) := by
  simp only [averageTreatmentEffectOn, treatmentEffectFunctional, id_eq,
    individualTreatmentEffect, setIntegral_univ, measureReal_def, measure_univ,
    ENNReal.toReal_one, div_one, integral_sub i₁ i₀, potentialOutcomeLaw]
  exact congrArg₂ (· - ·)
    (integral_map h₁.aemeasurable measurable_id.aestronglyMeasurable).symm
    (integral_map h₀.aemeasurable measurable_id.aestronglyMeasurable).symm

end Econometrics.Causal
