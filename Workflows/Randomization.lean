import Econometrics

/-!
# Test inversion under one-of-three complete randomization

The rejection event determines the coverage event under each null law. In the
experiment below, the observed outcome schedule varies with the assignment. At the true
constant effect, all realized assignments impute the same fixed control schedule.
-/

open Econometrics.Causal Econometrics.Statistics MeasureTheory
open scoped BigOperators

namespace Walkthrough.Randomization

noncomputable section

section Inversion

variable {Ω Θ Nuisance : Type*}

theorem inversion_noncoverage (reject : Θ → Set Ω) (θ : Θ) :
    {ω | θ ∉ invertTests reject ω} = reject θ :=
  noncoverageEvent_invertTests reject θ

variable [MeasurableSpace Ω]

theorem inversion_measurable (reject : Θ → Set Ω) (θ : Θ)
    (hreject : MeasurableSet (reject θ)) :
    MeasurableSet {ω | θ ∈ invertTests reject ω} :=
  measurableSet_coverageEvent_invertTests hreject

theorem singleLawCoverage (reject : Θ → Set Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Θ) {α : ℝ} (hreject : MeasurableSet (reject θ))
    (hsize : μ.real (reject θ) ≤ α) :
    1 - α ≤ μ.real {ω | θ ∈ invertTests reject ω} :=
  coverage_invertTests_of_size μ hreject hsize

/-- The common cutoff applies to all nuisance laws at each parameter. -/
theorem nuisanceLawCoverage (reject : Θ → Set Ω) (laws : Θ × Nuisance → Measure Ω)
    [∀ index, IsProbabilityMeasure (laws index)] {α : ℝ}
    (hreject : ∀ θ, MeasurableSet (reject θ))
    (hsize : ∀ θ η, (laws (θ, η)).real (reject θ) ≤ α) :
    ∀ θ η, 1 - α ≤ (laws (θ, η)).real {ω | θ ∈ invertTests reject ω} := by
  intro θ η
  exact uniformCoverage_invertTests_of_size laws Prod.fst (fun i => hreject i.1)
    (fun i => hsize i.1 i.2) (θ, η)

end Inversion

abbrev Assignment := Fin 3 → Bool
abbrev Outcomes := Fin 3 → ℝ

local instance : MeasurableSpace Assignment := ⊤

/- The assignment is uniform over the three possible choices.
   Repeating it here keeps this client standalone with just the public umbrella import. -/
def oneTreated : CompleteDesign (Fin 3) where
  treatedCount := 1
  treated_pos := by decide
  treated_lt_card := by decide

def onlyTreated (i : Fin 3) : Assignment := fun j => decide (j = i)

private theorem onlyTreated_true_iff (i j : Fin 3) : onlyTreated i j = true ↔ j = i := by
  simp [onlyTreated]

private def singletonAssignments : Fin 3 ↪ Assignment where
  toFun := onlyTreated
  inj' := by
    intro i j h
    exact (onlyTreated_true_iff j i).mp ((congrFun h i).symm.trans (by simp [onlyTreated]))

private theorem treatedUnits_onlyTreated (i : Fin 3) :
    (Finset.univ.filter fun j => onlyTreated i j = true) = {i} := by
  ext j
  simp [onlyTreated]

private theorem oneTreated_support :
    oneTreated.assignments = Finset.univ.map singletonAssignments := by
  classical
  ext z
  rw [oneTreated.mem_assignments_iff, Finset.mem_map]
  change (Finset.univ.filter fun i => z i = true).card = 1 ↔
    ∃ i ∈ Finset.univ, onlyTreated i = z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz
    refine ⟨i, Finset.mem_univ i, ?_⟩
    funext j
    have hj : z j = true ↔ j = i := by
      simpa using Finset.ext_iff.mp hi j
    cases h : z j <;> simp_all [onlyTreated]
  · rintro ⟨i, _, rfl⟩
    simp [treatedUnits_onlyTreated]

open scoped Classical in
private theorem oneTreated_law_real (s : Set Assignment) :
    oneTreated.law.real s =
      ((if onlyTreated 0 ∈ s then (1 : ℝ) else 0) +
        (if onlyTreated 1 ∈ s then 1 else 0) + (if onlyTreated 2 ∈ s then 1 else 0)) / 3 := by
  classical
  rw [Measure.real, CompleteDesign.law, Measure.uniformOfFinset_apply, oneTreated_support,
    Finset.filter_map, Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  have hsingleton (i : Fin 3) : singletonAssignments i = onlyTreated i := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc,
    Function.comp_apply, hsingleton]
  by_cases h0 : onlyTreated 0 ∈ s <;> by_cases h1 : onlyTreated 1 ∈ s <;>
    by_cases h2 : onlyTreated 2 ∈ s <;> simp [h0, h1, h2]

/-- Treated-arm mean minus control-arm mean, computed on the reassigned outcomes. -/
def score (z : Assignment) (y : Outcomes) : ℝ := differenceInMeans (fun _ => y) z

private theorem score_onlyTreated (i : Fin 3) (y : Outcomes) :
    score (onlyTreated i) y = y i - (2 : ℝ)⁻¹ * (∑ j, if j = i then 0 else y j) := by
  classical
  have hz : onlyTreated i ∈ oneTreated.assignments :=
    (oneTreated.mem_assignments_iff _).mpr (by simp [oneTreated, treatedUnits_onlyTreated])
  have hcontrol : (Finset.univ.filter (fun j => onlyTreated i j = false)).card = 2 := by
    simpa [oneTreated, CompleteDesign.controlCount] using (oneTreated.fixedCounts_of_mem hz).2
  unfold score differenceInMeans sampleAssignmentMean
  dsimp only
  rw [treatedUnits_onlyTreated, hcontrol, Finset.sum_filter]
  simp [onlyTreated, ite_not]

private theorem score_additive_onlyTreated (control : Outcomes) (τ : ℝ) (i : Fin 3) :
    score (onlyTreated i) (additiveAssignmentOutcome control τ (onlyTreated i)) =
      (3 / 2 : ℝ) * control i + τ - (∑ j, control j) / 2 := by
  rw [score_onlyTreated]
  have hsum : (∑ j, if j = i then 0 else additiveAssignmentOutcome control τ (onlyTreated i) j) =
      ∑ j, (control j - if j = i then control i else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj, additiveAssignmentOutcome, onlyTreated]
  rw [hsum, Finset.sum_sub_distrib]
  simp [additiveAssignmentOutcome, onlyTreated]
  ring

/-- At the true constant assignment effect, the imputed control outcomes are fixed. -/
theorem sharpNull_imputes_control (control : Outcomes) (τ : ℝ) (z : Assignment) :
    imputeControl z (additiveAssignmentOutcome control τ z) τ = control :=
  imputeControl_additiveAssignmentOutcome control τ z

/-- Conditional on any fixed additive schedule, coverage is over the assignment law. -/
theorem sharpNull_coverage (control : Outcomes) (τ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ oneTreated.law.real {z | τ ∈ sharpNullConfidenceSet oneTreated.law score α z
      (additiveAssignmentOutcome control τ z)} := by
  let reject : ℝ → Set Assignment := fun t =>
    {z | sharpNullPValue oneTreated.law score t z (additiveAssignmentOutcome control τ z) ≤ α}
  have hmeas : MeasurableSet (reject τ) := MeasurableSpace.measurableSet_top
  have hsize : oneTreated.law.real (reject τ) ≤ α := by
    simpa [reject, sharpNullPValue_additiveAssignmentOutcome] using
      measureReal_randomizationPValue_le oneTreated.law
        (fun z => score z (additiveAssignmentOutcome control τ z)) hα
  exact singleLawCoverage reject oneTreated.law τ hmeas hsize

private def observed (control : Outcomes) : Outcomes :=
  additiveAssignmentOutcome control 2 (onlyTreated 2)

private def referenceScore (control : Outcomes) (τ : ℝ) (i : Fin 3) : ℝ :=
  score (onlyTreated i) (additiveAssignmentOutcome
    (imputeControl (onlyTreated 2) (observed control) τ) τ (onlyTreated i))

/-- The upper-tail ordering is the ordering of the imputed controls. -/
private theorem referenceScore_le (control : Outcomes) (τ : ℝ) (i j : Fin 3) :
    referenceScore control τ i ≤ referenceScore control τ j ↔
      imputeControl (onlyTreated 2) (observed control) τ i ≤
        imputeControl (onlyTreated 2) (observed control) τ j := by
  unfold referenceScore
  rw [score_additive_onlyTreated, score_additive_onlyTreated]
  constructor <;> intro h <;> linarith

private theorem pValue_observed (control : Outcomes) (τ : ℝ) :
    sharpNullPValue oneTreated.law score τ (onlyTreated 2) (observed control) =
      ((if referenceScore control τ 2 ≤ referenceScore control τ 0 then (1 : ℝ) else 0) +
        (if referenceScore control τ 2 ≤ referenceScore control τ 1 then 1 else 0) + 1) / 3 := by
  classical
  simp only [sharpNullPValue, randomizationPValue]
  rw [oneTreated_law_real]
  by_cases h0 : referenceScore control τ 2 ≤ referenceScore control τ 0 <;>
    by_cases h1 : referenceScore control τ 2 ≤ referenceScore control τ 1 <;>
    simp only [referenceScore] at h0 h1 <;> simp [referenceScore, h0, h1]

theorem zeroEffect_pValue :
    sharpNullPValue oneTreated.law score 0 (onlyTreated 2) (observed (fun _ => 0)) = 1 / 3 := by
  rw [pValue_observed]
  norm_num [referenceScore_le, observed, additiveAssignmentOutcome, imputeControl, onlyTreated,
    Fin.ext_iff]

theorem trueEffect_pValue :
    sharpNullPValue oneTreated.law score 2 (onlyTreated 2) (observed (fun _ => 0)) = 1 := by
  rw [pValue_observed]
  norm_num [referenceScore_le, observed, additiveAssignmentOutcome, imputeControl, onlyTreated,
    Fin.ext_iff]

theorem zeroEffect_rejected : 0 ∉ sharpNullConfidenceSet oneTreated.law score (1 / 3)
    (onlyTreated 2) (observed (fun _ => 0)) := by
  change ¬ ¬ sharpNullPValue oneTreated.law score 0 (onlyTreated 2) (observed (fun _ => 0)) ≤ 1 / 3
  simp [zeroEffect_pValue]

theorem trueEffect_retained : 2 ∈ sharpNullConfidenceSet oneTreated.law score (1 / 3)
    (onlyTreated 2) (observed (fun _ => 0)) := by
  change ¬ sharpNullPValue oneTreated.law score 2 (onlyTreated 2) (observed (fun _ => 0)) ≤ 1 / 3
  norm_num [trueEffect_pValue]

theorem constantScore_pValue (z : Assignment) (y : Outcomes) (τ : ℝ) :
    sharpNullPValue oneTreated.law (fun _ _ => 7) τ z y = 1 :=
  randomizationPValue_const oneTreated.law 7 z

/-- Raising unit one's control outcome creates a tie with the realized statistic at zero. -/
private def changedControl (i : Fin 3) : ℝ := if i = 1 then 2 else 0

theorem changedControl_pValue :
    sharpNullPValue oneTreated.law score 0 (onlyTreated 2) (observed changedControl) = 2 / 3 := by
  rw [pValue_observed]
  norm_num [referenceScore_le, observed, additiveAssignmentOutcome, imputeControl, changedControl,
    onlyTreated, Fin.ext_iff]

theorem changedControl_retains_zero : 0 ∈ sharpNullConfidenceSet oneTreated.law score (1 / 3)
    (onlyTreated 2) (observed changedControl) := by
  change ¬ sharpNullPValue oneTreated.law score 0 (onlyTreated 2) (observed changedControl) ≤ 1 / 3
  norm_num [changedControl_pValue]

/-- The schedule has control outcomes zero and treated outcomes `0`, `1`, and `2`. -/
def heterogeneousOutcome (z : Assignment) (i : Fin 3) : ℝ := if z i then i.val else 0

/-- For this heterogeneous schedule, two assignments always give different imputed controls. -/
theorem heterogeneousOutcome_no_common_imputation (τ : ℝ) :
    imputeControl (onlyTreated 0) (heterogeneousOutcome (onlyTreated 0)) τ ≠
      imputeControl (onlyTreated 2) (heterogeneousOutcome (onlyTreated 2)) τ := by
  intro h
  have hzero := congrFun h (0 : Fin 3)
  have htwo := congrFun h (2 : Fin 3)
  norm_num [imputeControl, heterogeneousOutcome, onlyTreated, Fin.ext_iff] at hzero htwo
  linarith

end

end Walkthrough.Randomization
