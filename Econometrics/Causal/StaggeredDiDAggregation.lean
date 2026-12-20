module

public import Econometrics.Causal.StaggeredDiD
public import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Observable event-time aggregation

At an event time, keep only cohorts with a valid baseline, follow-up within the
declared observation window, and an available untreated comparison. Normalize cohort
masses over the included cohorts.
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.StaggeredDiD

structure AggregationRule where
  cohorts : Finset ℕ
  horizon : ℕ
  comparison : ℕ → Cohort

namespace AggregationRule

def Eligible (r : AggregationRule) (obs : ObservedMoments) (e g : ℕ) : Prop :=
  0 < g ∧ g + e ≤ r.horizon ∧ UntreatedThrough (r.comparison g) (g + e) ∧
    0 < obs.cohortMass (some g) ∧ 0 < obs.cohortMass (r.comparison g)

open scoped Classical in
noncomputable def included (r : AggregationRule) (obs : ObservedMoments) (e : ℕ) : Finset ℕ :=
  r.cohorts.filter (r.Eligible obs e)

@[simp]
theorem mem_included (r : AggregationRule) (obs : ObservedMoments) (e g : ℕ) :
    g ∈ r.included obs e ↔ g ∈ r.cohorts ∧ r.Eligible obs e g := by
  classical
  exact Finset.mem_filter

noncomputable def totalMass (r : AggregationRule) (obs : ObservedMoments) (e : ℕ) : ℝ :=
  ∑ g ∈ r.included obs e, obs.cohortMass (some g)

theorem totalMass_pos (r : AggregationRule) (obs : ObservedMoments) (e : ℕ)
    (h : (r.included obs e).Nonempty) : 0 < r.totalMass obs e :=
  Finset.sum_pos (fun g hg => ((r.mem_included obs e g).mp hg).2.2.2.2.1) h

/-- Relative cohort mass among the included cohorts. Defined as zero outside this support. -/
noncomputable def weight (r : AggregationRule) (obs : ObservedMoments) (e g : ℕ) : ℝ :=
  if g ∈ r.included obs e then obs.cohortMass (some g) / r.totalMass obs e else 0

theorem weight_eq_of_mem (r : AggregationRule) (obs : ObservedMoments) (e g : ℕ)
    (hg : g ∈ r.included obs e) :
    r.weight obs e g = obs.cohortMass (some g) / r.totalMass obs e := by
  simp [weight, hg]

theorem weight_nonneg (r : AggregationRule) (obs : ObservedMoments) (e g : ℕ) :
    0 ≤ r.weight obs e g := by
  by_cases hg : g ∈ r.included obs e
  · have hp := ((r.mem_included obs e g).mp hg).2.2.2.2.1
    rw [r.weight_eq_of_mem obs e g hg]
    exact div_nonneg hp.le (r.totalMass_pos obs e ⟨g, hg⟩).le
  · simp [weight, hg]

theorem sum_weight (r : AggregationRule) (obs : ObservedMoments) (e : ℕ)
    (h : (r.included obs e).Nonempty) :
    (∑ g ∈ r.included obs e, r.weight obs e g) = 1 := by
  calc
    _ = ∑ g ∈ r.included obs e, obs.cohortMass (some g) / r.totalMass obs e :=
      Finset.sum_congr rfl fun g hg => r.weight_eq_of_mem obs e g hg
    _ = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (r.totalMass_pos obs e h).ne'

/-- Observed event-time contrast using baseline `g-1` for each included cohort. -/
noncomputable def observedAggregate (r : AggregationRule) (obs : ObservedMoments) (e : ℕ) : ℝ :=
  ∑ g ∈ r.included obs e, r.weight obs e g *
    obs.did (some g) (r.comparison g) (g - 1) (g + e)

variable {U : Type*} [Fintype U]

/-- Population ATT averaged with the same eligible-cohort mass weights. -/
noncomputable def targetAggregate (r : AggregationRule) (m : Model U) (e : ℕ) : ℝ :=
  ∑ g ∈ r.included m.observed e, r.weight m.observed e g * m.att (some g) (g + e)

def Admissible (r : AggregationRule) (e : ℕ) (m : Model U) : Prop :=
  m.NoAnticipation ∧ (r.included m.observed e).Nonempty ∧
    ∀ g ∈ r.included m.observed e, m.ParallelTrends (some g) (r.comparison g) (g - 1) (g + e)

/-- At each event time, the weighted effect is computed from the observed law. -/
theorem observedAggregate_eq_targetAggregate (r : AggregationRule) (m : Model U) (e : ℕ)
    (hm : r.Admissible e m) :
    r.observedAggregate m.observed e = r.targetAggregate m e := by
  unfold observedAggregate targetAggregate
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨hPos, _, hControl, hMass, hCompMass⟩ := ((r.mem_included m.observed e g).mp hg).2
  rw [m.cohortTime_eq_att g (g - 1) (g + e) (r.comparison g)
    (by omega) (Nat.le_add_right _ _) hControl hm.1 (hm.2.2 g hg) ⟨hMass, hCompMass⟩]

/-- Both the included cohort set and its normalized weights use the observed law, so
the aggregate is point identified at every attainable admissible observed law. -/
theorem pointIdentified_aggregate (r : AggregationRule) (m : Model U) (e : ℕ)
    (hm : r.Admissible e m) :
    Identification.PointIdentified (fun m' : Model U => r.Admissible e m') Model.observed
      (fun m => r.targetAggregate m e) m.observed := by
  refine Identification.pointIdentified_of_constant m hm rfl
    (t := r.observedAggregate m.observed e) ?_
  intro m' hm' hobs
  rw [← r.observedAggregate_eq_targetAggregate m' e hm', hobs]

end AggregationRule

end Econometrics.Causal.StaggeredDiD
