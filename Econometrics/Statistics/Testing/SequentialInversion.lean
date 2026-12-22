module

public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Anytime-valid inversion of nonnegative supermartingales -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Econometrics.Statistics.Sequential

variable {Ω Θ : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m} {E : ℕ → Ω → ℝ}

/-- The event of a crossing by the given horizon, including time zero. -/
def crossesBy (E : ℕ → Ω → ℝ) (b : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∃ n ≤ N, b ≤ E n ω}

/-- The event of a crossing at any finite time. -/
def crosses (E : ℕ → Ω → ℝ) (b : ℝ) : Set Ω :=
  {ω | ∃ n, b ≤ E n ω}

theorem measurableSet_crossesBy (hE : StronglyAdapted ℱ E) (b : ℝ) (N : ℕ) :
    MeasurableSet (crossesBy E b N) := by
  have h : crossesBy E b N = ⋃ n, ⋃ (_ : n ≤ N), {ω | b ≤ E n ω} := by
    ext ω
    simp [crossesBy]
  rw [h]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const ((hE n).measurable.mono (ℱ.le n) le_rfl)

theorem measurableSet_crosses (hE : StronglyAdapted ℱ E) (b : ℝ) :
    MeasurableSet (crosses E b) := by
  have h : crosses E b = ⋃ n, {ω | b ≤ E n ω} := by
    ext ω
    simp [crosses]
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_le measurable_const ((hE n).measurable.mono (ℱ.le n) le_rfl)

/-- Stop at the first crossing through horizon `N`, and at `N` if no crossing occurs. -/
noncomputable def firstCrossing (E : ℕ → Ω → ℝ) (b : ℝ) (N : ℕ) (ω : Ω) : WithTop ℕ :=
  (Function.hittingBtwn (E · ω) {x : ℝ | b ≤ x} 0 N : ℕ)

theorem firstCrossing_isStoppingTime (hE : StronglyAdapted ℱ E) (b : ℝ) (N : ℕ) :
    IsStoppingTime ℱ (firstCrossing E b N) :=
  hE.adapted.isStoppingTime_hittingBtwn measurableSet_Ici

theorem firstCrossing_le (b : ℝ) (N : ℕ) (ω : Ω) : firstCrossing E b N ω ≤ N := by
  unfold firstCrossing
  exact_mod_cast (Function.hittingBtwn_le (E · ω) {x : ℝ | b ≤ x} 0 N)

/-- Bounded optional stopping applied to the first crossing. -/
theorem mul_measure_crossesBy_le [IsProbabilityMeasure μ]
    (hE : Supermartingale E ℱ μ) (hnonneg : ∀ n ω, 0 ≤ E n ω)
    (hinit : (∫ ω, E 0 ω ∂μ) ≤ 1) (b : ℝ≥0) (N : ℕ) :
    (b : ℝ≥0∞) * μ (crossesBy E b N) ≤ 1 := by
  let τ := firstCrossing E (b : ℝ) N
  have hτ : IsStoppingTime ℱ τ := firstCrossing_isStoppingTime hE.stronglyAdapted b N
  have hbound : ∀ ω, τ ω ≤ N := firstCrossing_le b N
  have hstop : (∫ ω, stoppedValue E τ ω ∂μ) ≤ ∫ ω, E 0 ω ∂μ := by
    have h := hE.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
      (fun ω => by exact bot_le) hbound
    simpa [stoppedValue, Pi.neg_apply, integral_neg, neg_le_neg_iff] using h
  have hmeas := measurableSet_crossesBy hE.stronglyAdapted (b : ℝ) N
  have hle : ∀ ω ∈ crossesBy E b N, (b : ℝ) ≤ stoppedValue E τ ω := by
    rintro ω ⟨n, hn, hb⟩
    exact stoppedValue_hittingBtwn_mem (u := E) (s := Set.Ici (b : ℝ)) (n := 0) (m := N)
      (ω := ω) ⟨n, ⟨Nat.zero_le _, hn⟩, hb⟩
  have hI : Integrable (stoppedValue E τ) μ :=
    integrable_stoppedValue ℕ hτ hE.integrable hbound
  have hmass := setIntegral_ge_of_const_le_real hmeas (measure_ne_top μ _) hle hI.integrableOn
  have hsubset : (∫ ω in crossesBy E b N, stoppedValue E τ ω ∂μ) ≤
      ∫ ω, stoppedValue E τ ω ∂μ := by
    exact setIntegral_le_integral hI (Eventually.of_forall fun ω => hnonneg _ _)
  rw [← ENNReal.ofReal_one, ENNReal.le_ofReal_iff_toReal_le
    (ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)) (by norm_num), ENNReal.toReal_mul]
  exact hmass.trans (hsubset.trans (hstop.trans hinit))

/-- Ville's inequality with an arbitrary positive finite threshold. -/
theorem measure_crosses_le [IsProbabilityMeasure μ]
    (hE : Supermartingale E ℱ μ) (hnonneg : ∀ n ω, 0 ≤ E n ω)
    (hinit : (∫ ω, E 0 ω ∂μ) ≤ 1) {b : ℝ≥0} (hb : b ≠ 0) :
    μ (crosses E b) ≤ (b : ℝ≥0∞)⁻¹ := by
  have hm : Monotone (crossesBy E (b : ℝ)) := by
    rintro i j hij ω ⟨n, hn, hc⟩
    exact ⟨n, hn.trans hij, hc⟩
  have hUnion : crosses E b = ⋃ n, crossesBy E b n := by
    ext ω
    simp only [mem_iUnion, crossesBy, crosses, mem_ofPred_eq]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  rw [hUnion, Monotone.measure_iUnion hm]
  refine iSup_le fun n => ?_
  rw [← one_div, ENNReal.le_div_iff_mul_le (by simp [hb]) (by simp), mul_comm]
  exact mul_measure_crossesBy_le hE hnonneg hinit b n

/-- Inversion retains the parameters whose own process has not crossed by time `N`. -/
def confidenceSet (e : Θ → ℕ → Ω → ℝ) (b : ℝ) (N : ℕ) (ω : Ω) : Set Θ :=
  {θ | ω ∉ crossesBy (e θ) b N}

/-- One probability bound controls exclusion at any time under the true null. -/
theorem simultaneous_miscoverage_le [IsProbabilityMeasure μ]
    (e : Θ → ℕ → Ω → ℝ) (θ : Θ) (hE : Supermartingale (e θ) ℱ μ)
    (hnonneg : ∀ n ω, 0 ≤ e θ n ω) (hinit : (∫ ω, e θ 0 ω ∂μ) ≤ 1)
    {b : ℝ≥0} (hb : b ≠ 0) :
    μ {ω | ∃ n, θ ∉ confidenceSet e b n ω} ≤ (b : ℝ≥0∞)⁻¹ := by
  have h : {ω | ∃ n, θ ∉ confidenceSet e b n ω} = crosses (e θ) b := by
    ext ω
    simp only [confidenceSet, crosses, crossesBy, mem_ofPred_eq, not_not]
    exact ⟨fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩⟩
  rw [h]
  exact measure_crosses_le hE hnonneg hinit hb

/-- Every finite-valued stopping rule inherits the simultaneous bound. -/
theorem stopped_miscoverage_le [IsProbabilityMeasure μ]
    (e : Θ → ℕ → Ω → ℝ) (θ : Θ) (hE : Supermartingale (e θ) ℱ μ)
    (hnonneg : ∀ n ω, 0 ≤ e θ n ω) (hinit : (∫ ω, e θ 0 ω ∂μ) ≤ 1)
    {b : ℝ≥0} (hb : b ≠ 0) (τ : Ω → ℕ) :
    μ {ω | θ ∉ confidenceSet e b (τ ω) ω} ≤ (b : ℝ≥0∞)⁻¹ :=
  calc
    _ ≤ μ {ω | ∃ n, θ ∉ confidenceSet e b n ω} :=
      measure_mono fun ω hω => ⟨τ ω, hω⟩
    _ ≤ _ := simultaneous_miscoverage_le e θ hE hnonneg hinit hb

end Econometrics.Statistics.Sequential
