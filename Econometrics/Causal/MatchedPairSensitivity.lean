module

public import Econometrics.Statistics.Testing.FiniteRandomization
public import Econometrics.Statistics.Testing.Inversion
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite matched-pair sensitivity analysis

Under the sharp null the outcome contrasts and their ranks are fixed. A
Boolean assignment sign records whether the higher response in its pair is
treated. Independent pairs may have distinct assignment probabilities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Econometrics.Causal.MatchedPair

abbrev Chance := Set.Icc (0 : ℝ) 1

noncomputable def coin (p : Chance) : Measure Bool :=
  bernoulliMeasure true false p

instance (p : Chance) : IsProbabilityMeasure (coin p) := by unfold coin; infer_instance

private theorem coin_eq (p : Chance) :
    coin p = ENNReal.ofReal (p : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac false := by
  simp only [coin, bernoulliMeasure_def, ← Measure.coe_nnreal_smul, ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private noncomputable def coupling (p q : Chance) : Measure (Bool × Bool) :=
  ENNReal.ofReal (p : ℝ) • Measure.dirac (true, true) +
    ENNReal.ofReal ((q : ℝ) - (p : ℝ)) • Measure.dirac (false, true) +
    ENNReal.ofReal (1 - (q : ℝ)) • Measure.dirac (false, false)

private theorem coupling_fst (p q : Chance) (hpq : p ≤ q) :
    (coupling p q).map Prod.fst = coin p := by
  rw [coin_eq]
  simp only [coupling, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst]
  rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hpq) (sub_nonneg.mpr q.2.2)]
  rw [show (q : ℝ) - p + (1 - q) = 1 - p by ring]

private theorem coupling_snd (p q : Chance) (hpq : p ≤ q) :
    (coupling p q).map Prod.snd = coin q := by
  rw [coin_eq]
  simp only [coupling, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' measurable_snd]
  rw [← add_smul, ← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr hpq),
    show (p : ℝ) + ((q : ℝ) - p) = q by ring]

private theorem coupling_probability (p q : Chance) (hpq : p ≤ q) :
    IsProbabilityMeasure (coupling p q) := by
  refine ⟨?_⟩
  have h := congrArg (fun μ : Measure Bool => μ Set.univ) (coupling_fst p q hpq)
  change (coupling p q).map Prod.fst Set.univ = coin p Set.univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  exact h.trans (measure_univ (μ := coin p))

private theorem coupling_le (p q : Chance) : ∀ᵐ z ∂coupling p q, z.1 ≤ z.2 := by
  simp only [coupling, ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩,
    Measure.ae_smul_measure ?_ _⟩ <;>
    simp [ae_dirac_eq]

variable {I : Type*} [Fintype I]

/-- Product assignment law for independent matched pairs. -/
noncomputable def assignmentLaw (p : I → Chance) : Measure (I → Bool) :=
  Measure.pi (fun i => coin (p i))

instance (p : I → Chance) : IsProbabilityMeasure (assignmentLaw p) := by
  unfold assignmentLaw
  infer_instance

/-- The signed statistic adds each fixed weight when the higher response is treated. -/
noncomputable def statistic (weight : I → ℝ) (z : I → Bool) : ℝ :=
  ∑ i, if z i then weight i else 0

theorem statistic_mono (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {x y : I → Bool} (hxy : x ≤ y) : statistic weight x ≤ statistic weight y := by
  apply Finset.sum_le_sum
  intro i _
  have hi := hxy i
  cases hx : x i <;> cases hy : y i
  · simp
  · simpa [hx,hy] using hw i
  · rw [hx,hy] at hi
    exact ((by decide : ¬ true ≤ false) hi).elim
  · simp

/-- Independent assignment signs admit a monotone product coupling. This gives
stochastic domination of every upper tail of the nonnegative weighted statistic. -/
theorem assignmentLaw_tail_mono (p q : I → Chance) (hpq : ∀ i, p i ≤ q i)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) (t : ℝ) :
    assignmentLaw p {x | t ≤ statistic weight x} ≤ assignmentLaw q {x | t ≤ statistic weight x} := by
  let κ (i : I) := coupling (p i) (q i)
  let _ (i : I) : IsProbabilityMeasure (κ i) := coupling_probability (p i) (q i) (hpq i)
  let L (z : I → Bool × Bool) : I → Bool := fun i => (z i).1
  let R (z : I → Bool × Bool) : I → Bool := fun i => (z i).2
  have hL : MeasurePreserving L (Measure.pi κ) (assignmentLaw p) :=
    measurePreserving_pi κ (fun i => coin (p i)) (f := fun _ => Prod.fst)
      (fun i => ⟨measurable_fst, coupling_fst (p i) (q i) (hpq i)⟩)
  have hR : MeasurePreserving R (Measure.pi κ) (assignmentLaw q) :=
    measurePreserving_pi κ (fun i => coin (q i)) (f := fun _ => Prod.snd)
      (fun i => ⟨measurable_snd, coupling_snd (p i) (q i) (hpq i)⟩)
  have hT : MeasurableSet {x : I → Bool | t ≤ statistic weight x} :=
    (Set.toFinite _).measurableSet
  rw [← hL.map_eq, ← hR.map_eq, Measure.map_apply hL.measurable hT, Measure.map_apply hR.measurable hT]
  apply measure_mono_ae
  have hordered : ∀ᵐ z ∂Measure.pi κ, ∀ i, (z i).1 ≤ (z i).2 := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval κ i).ae (coupling_le (p i) (q i))
  filter_upwards [hordered] with z hz h
  change t ≤ statistic weight (L z) at h
  change t ≤ statistic weight (R z)
  exact h.trans (statistic_mono weight hw hz)

/-- The sensitivity model requires the positive-sign odds to be between
`1 / Γ` and `Γ`. These inequalities are written after cross-multiplication. -/
structure OddsBound (p : I → Chance) (Γ : ℝ) : Prop where
  one_le : 1 ≤ Γ
  lower : ∀ i, 1 - (p i : ℝ) ≤ Γ * (p i : ℝ)
  upper : ∀ i, (p i : ℝ) ≤ Γ * (1 - (p i : ℝ))

noncomputable def lowerChance (Γ : ℝ) (hΓ : 1 ≤ Γ) : Chance :=
  ⟨1 / (1 + Γ), div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

noncomputable def upperChance (Γ : ℝ) (hΓ : 1 ≤ Γ) : Chance :=
  ⟨Γ / (1 + Γ), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

omit [Fintype I] in
theorem oddsBound_iff (p : I → Chance) (Γ : ℝ) (hΓ : 1 ≤ Γ) :
    OddsBound p Γ ↔ ∀ i, lowerChance Γ hΓ ≤ p i ∧ p i ≤ upperChance Γ hΓ := by
  have hden : 0 < 1 + Γ := by linarith
  constructor
  · intro h i
    change 1 / (1 + Γ) ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ Γ / (1 + Γ)
    constructor
    · apply (div_le_iff₀ hden).2
      nlinarith [h.lower i]
    · apply (le_div_iff₀ hden).2
      nlinarith [h.upper i]
  · intro h
    refine ⟨hΓ,?_,?_⟩
    · intro i
      have hi : 1 / (1 + Γ) ≤ (p i : ℝ) := (h i).1
      nlinarith [(div_le_iff₀ hden).1 hi]
    · intro i
      have hi : (p i : ℝ) ≤ Γ / (1 + Γ) := (h i).2
      nlinarith [(le_div_iff₀ hden).1 hi]

/-- The tail probability is maximized by putting every pair at its upper
allowed positive-sign probability. -/
theorem sensitivity_tail_bound (p : I → Chance) {Γ : ℝ} (h : OddsBound p Γ)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) (t : ℝ) :
    assignmentLaw p {x | t ≤ statistic weight x} ≤
      assignmentLaw (fun _ : I => upperChance Γ h.one_le) {x | t ≤ statistic weight x} :=
  assignmentLaw_tail_mono p _ (fun i => ((oddsBound_iff p Γ h.one_le).1 h i).2) weight hw t

/-- Midrank weights for absolute paired differences, omitting zero differences. -/
noncomputable def signedRankWeight (difference : I → ℝ) (i : I) : ℝ := by
  classical
  exact if difference i = 0 then 0 else
    ((Finset.univ.filter fun j => 0 < |difference j| ∧ |difference j| < |difference i|).card : ℝ) +
      (((Finset.univ.filter fun j => |difference j| = |difference i|).card : ℝ) + 1) / 2

theorem signedRankWeight_nonneg (difference : I → ℝ) (i : I) :
    0 ≤ signedRankWeight difference i := by
  unfold signedRankWeight
  split_ifs <;> positivity

/-- The upper sensitivity p-value includes ties in its tail. -/
noncomputable def upperPValue (weight : I → ℝ) (Γ : ℝ) (hΓ : 1 ≤ Γ) (z : I → Bool) : ℝ :=
  Statistics.randomizationPValue (assignmentLaw (fun _ : I => upperChance Γ hΓ)) (statistic weight) z

theorem measureReal_upperPValue_le (p : I → Chance) {Γ : ℝ} (h : OddsBound p Γ)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) {α : ℝ} (hα : 0 ≤ α) :
    (assignmentLaw p).real {z | upperPValue weight Γ h.one_le z ≤ α} ≤ α := by
  have hsub : {z | upperPValue weight Γ h.one_le z ≤ α} ⊆
      {z | Statistics.randomizationPValue (assignmentLaw p) (statistic weight) z ≤ α} := by
    intro z hz
    have hl := sensitivity_tail_bound p h weight hw (statistic weight z)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hl).trans hz
  exact (measureReal_mono hsub).trans
    (Statistics.measureReal_randomizationPValue_le _ _ hα)

/-- Inverting sensitivity tests at the true sharp null has coverage at least
`1 − α`. Each candidate null supplies its own adjusted pair differences. -/
theorem sensitivity_inversion_coverage {Θ : Type*} (p : I → Chance) {Γ : ℝ}
    (h : OddsBound p Γ) (difference : Θ → I → ℝ) (θ : Θ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (assignmentLaw p).real
      {z | θ ∈ Statistics.invertTests
        (fun t => {x | upperPValue (signedRankWeight (difference t)) Γ h.one_le x ≤ α}) z} := by
  apply Statistics.coverage_invertTests_of_size (assignmentLaw p) (Set.toFinite _).measurableSet
  exact measureReal_upperPValue_le p h _ (signedRankWeight_nonneg (difference θ)) hα

/-- Inversion on raw observations can reconstruct signs separately for each
candidate sharp null. Only the pushforward law at the true null supplies the
size calculation. This allows sign reversals as a candidate shift changes. -/
theorem sensitivity_inversion_coverage_of_signMap {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I → Chance) {Γ : ℝ}
    (h : OddsBound p Γ) (difference : Θ → I → ℝ) (sign : Θ → Ω → I → Bool)
    (θ : Θ) (hsign : Measurable (sign θ)) (hlaw : μ.map (sign θ) = assignmentLaw p)
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {z | θ ∈ Statistics.invertTests
      (fun t => {x | upperPValue (signedRankWeight (difference t)) Γ h.one_le (sign t x) ≤ α}) z} := by
  let reject : Set (I → Bool) :=
    {x | upperPValue (signedRankWeight (difference θ)) Γ h.one_le x ≤ α}
  have hm : MeasurableSet reject := (Set.toFinite _).measurableSet
  have hs : μ.real ((sign θ) ⁻¹' reject) = (assignmentLaw p).real reject := by
    simp only [measureReal_def]
    rw [← Measure.map_apply hsign hm, hlaw]
  apply Statistics.coverage_invertTests_of_size μ (hsign hm)
  rw [hs]
  exact measureReal_upperPValue_le p h _ (signedRankWeight_nonneg (difference θ)) hα

omit [Fintype I] in
/-- At Γ = 1 every sensitivity-compatible assignment probability is fair. -/
theorem chance_eq_half_of_oddsBound_one (p : I → Chance) (h : OddsBound p 1) (i : I) :
    (p i : ℝ) = 1/2 := by
  have hi := (oddsBound_iff p 1 le_rfl).1 h i
  change 1 / (1 + 1) ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 / (1 + 1) at hi
  norm_num at hi
  exact le_antisymm hi.2 hi.1

end Econometrics.Causal.MatchedPair
