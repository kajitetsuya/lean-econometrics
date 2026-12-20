module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Staggered-adoption cohort-time effects

A cohort is its first treatment date or the never-treated group. The target compares
the factual adoption path with never adopting. The observed input contains cohort
masses and outcome moments at each date. The comparison cohort must be untreated at
the follow-up date.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.StaggeredDiD

abbrev Cohort := Option ℕ

/-- The cohort has not adopted by the given date. -/
def UntreatedThrough (c : Cohort) (t : ℕ) : Prop :=
  match c with
  | none => True
  | some g => t < g

instance (c : Cohort) (t : ℕ) : Decidable (UntreatedThrough c t) := by
  cases c <;> unfold UntreatedThrough <;> infer_instance

theorem untreatedThrough_of_le {c : Cohort} {b t : ℕ} (hc : UntreatedThrough c t)
    (hbt : b ≤ t) : UntreatedThrough c b := by
  cases c with
  | none => trivial
  | some g => exact lt_of_le_of_lt hbt hc

/-- A finite law of latent units and their cohort-indexed potential outcome paths. -/
structure Model (U : Type*) [Fintype U] where
  mass : U → ℝ
  mass_nonneg : ∀ u, 0 ≤ mass u
  mass_sum : ∑ u, mass u = 1
  cohort : U → Cohort
  outcome : U → Cohort → ℕ → ℝ

/-- Observable cohort probabilities and unnormalized cohort outcome moments. -/
structure ObservedMoments where
  cohortMass : Cohort → ℝ
  outcomeMoment : Cohort → ℕ → ℝ

namespace ObservedMoments

noncomputable def mean (obs : ObservedMoments) (c : Cohort) (t : ℕ) : ℝ :=
  obs.outcomeMoment c t / obs.cohortMass c

/-- A contrast of outcome changes between a target and a comparison cohort. -/
noncomputable def did (obs : ObservedMoments) (c control : Cohort) (b t : ℕ) : ℝ :=
  (obs.mean c t - obs.mean c b) - (obs.mean control t - obs.mean control b)

end ObservedMoments

namespace Model

variable {U : Type*} [Fintype U]

def cellWeight (m : Model U) (c : Cohort) (u : U) : ℝ :=
  if m.cohort u = c then m.mass u else 0

def cohortMass (m : Model U) (c : Cohort) : ℝ :=
  ∑ u, m.cellWeight c u

/-- Consistency selects the potential outcome path at the factual adoption date. -/
def observedOutcome (m : Model U) (u : U) (t : ℕ) : ℝ :=
  m.outcome u (m.cohort u) t

def observed (m : Model U) : ObservedMoments where
  cohortMass := m.cohortMass
  outcomeMoment c t := ∑ u, m.cellWeight c u * m.observedOutcome u t

/-- Cohort mean of potential outcomes under a fixed adoption path. -/
noncomputable def potentialMean (m : Model U) (c path : Cohort) (t : ℕ) : ℝ :=
  (∑ u, m.cellWeight c u * m.outcome u path t) / m.cohortMass c

/-- The factual-versus-untreated mean effect for cohort `c` at date `t`. -/
noncomputable def att (m : Model U) (c : Cohort) (t : ℕ) : ℝ :=
  m.potentialMean c c t - m.potentialMean c none t

/-- Before factual adoption, each outcome agrees with its never-treated path. -/
def NoAnticipation (m : Model U) : Prop :=
  ∀ u t, UntreatedThrough (m.cohort u) t → m.observedOutcome u t = m.outcome u none t

/-- Parallel trends compares the two cohort means under the never-treated path. -/
def ParallelTrends (m : Model U) (c control : Cohort) (b t : ℕ) : Prop :=
  m.potentialMean c none t - m.potentialMean c none b =
    m.potentialMean control none t - m.potentialMean control none b

theorem observed_mean_eq_potentialMean (m : Model U) (c : Cohort) (t : ℕ) :
    m.observed.mean c t = m.potentialMean c c t := by
  unfold ObservedMoments.mean observed potentialMean
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : m.cohort u = c <;> simp [cellWeight, observedOutcome, h]

theorem observed_mean_eq_untreated (m : Model U) (hNo : m.NoAnticipation) (c : Cohort)
    (t : ℕ) (hUntreated : UntreatedThrough c t) :
    m.observed.mean c t = m.potentialMean c none t := by
  unfold ObservedMoments.mean observed potentialMean
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : m.cohort u = c
  · have hU : UntreatedThrough (m.cohort u) t := h.symm ▸ hUntreated
    simp [cellWeight, h, hNo u t hU]
  · simp [cellWeight, h]

/-- A two-period contrast identifies the target effect if the target is untreated at
baseline and the comparison cohort is untreated at both dates. -/
theorem twoPeriod_eq_att (m : Model U) (c control : Cohort) (b t : ℕ)
    (hNo : m.NoAnticipation) (hTrend : m.ParallelTrends c control b t)
    (hcb : UntreatedThrough c b) (hdb : UntreatedThrough control b)
    (hdt : UntreatedThrough control t)
    (hOverlap : 0 < m.cohortMass c ∧ 0 < m.cohortMass control) :
    m.observed.did c control b t = m.att c t := by
  obtain ⟨_, _⟩ := hOverlap
  unfold ObservedMoments.did att
  rw [m.observed_mean_eq_untreated hNo c b hcb,
    m.observed_mean_eq_untreated hNo control t hdt,
    m.observed_mean_eq_untreated hNo control b hdb, m.observed_mean_eq_potentialMean,
    ← hTrend]
  ring

/-- Cohort-time identification using either a never-treated or a later-treated cohort. -/
theorem cohortTime_eq_att (m : Model U) (g b t : ℕ) (control : Cohort)
    (hBase : b < g) (hPost : g ≤ t) (hControl : UntreatedThrough control t)
    (hNo : m.NoAnticipation) (hTrend : m.ParallelTrends (some g) control b t)
    (hOverlap : 0 < m.cohortMass (some g) ∧ 0 < m.cohortMass control) :
    m.observed.did (some g) control b t = m.att (some g) t :=
  m.twoPeriod_eq_att (some g) control b t hNo hTrend hBase
    (untreatedThrough_of_le hControl ((Nat.le_of_lt hBase).trans hPost)) hControl hOverlap

def CohortTimeAdmissible (g b t : ℕ) (control : Cohort) (m : Model U) : Prop :=
  m.NoAnticipation ∧ m.ParallelTrends (some g) control b t ∧
    0 < m.cohortMass (some g) ∧ 0 < m.cohortMass control

/-- The observed cohort law point identifies the cohort-time effect at every attainable
admissible law with a valid comparison and baseline. -/
theorem pointIdentified_cohortTime (m : Model U) (g b t : ℕ) (control : Cohort)
    (hBase : b < g) (hPost : g ≤ t) (hControl : UntreatedThrough control t)
    (hm : m.CohortTimeAdmissible g b t control) :
    Identification.PointIdentified (CohortTimeAdmissible (U := U) g b t control)
      observed (fun m => m.att (some g) t) m.observed := by
  refine Identification.pointIdentified_of_constant m hm rfl
    (t := m.observed.did (some g) control b t) ?_
  intro m' hm' ho
  rw [← m'.cohortTime_eq_att g b t control hBase hPost hControl hm'.1 hm'.2.1 hm'.2.2, ho]

end Model

end Econometrics.Causal.StaggeredDiD
