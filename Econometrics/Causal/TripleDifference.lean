module

public import Econometrics.Causal.StaggeredDiD
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Triple differences with a potentially affected reference group

Olden and Møen (2022), Econometrics Journal 25, pp. 535–537, equations
(3.3)–(3.4), (5.1)–(5.4). Each model is the law within one subgroup.
Cohorts index the policy adoption date of a jurisdiction, including within
a reference subgroup. The policy can affect both subgroups. These are
population statements about conditional means, with no sampling claim.
-/

@[expose] public section

namespace Econometrics.Causal.StaggeredDiD.Model

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The untreated trend of the target cohort less that of the comparison.
Olden and Møen (2022), p. 537, equation (5.4), regrouped by subgroup. -/
noncomputable def trendBias (m : Model U) (c control : Cohort) (b t : ℕ) : ℝ :=
  (m.potentialMean c none t - m.potentialMean c none b) -
    (m.potentialMean control none t - m.potentialMean control none b)

/-- Subgroup population decomposition allowing nonparallel trends.
Local derivation from Olden and Møen (2022), pp. 536–537, equations (5.1)–(5.3).
This algebraic identity uses the totalized means, even at empty cells. -/
theorem did_eq_att_add_bias (m : Model U) (g b t : ℕ) (control : Cohort)
    (hBase : b < g) (hPost : g ≤ t) (hControl : UntreatedThrough control t)
    (hNo : m.NoAnticipation) :
    m.observed.did (some g) control b t =
      m.att (some g) t + m.trendBias (some g) control b t := by
  unfold ObservedMoments.did att trendBias
  rw [m.observed_mean_eq_untreated hNo (some g) b hBase,
    m.observed_mean_eq_untreated hNo control t hControl,
    m.observed_mean_eq_untreated hNo control b
      (untreatedThrough_of_le hControl (hBase.le.trans hPost)),
    m.observed_mean_eq_potentialMean]
  abel

/-- Triple differences recover the effect difference exactly when the two
untreated trend biases agree. This extends Olden and Møen (2022), p. 537,
equation (5.4), to an affected reference group. The identity holds for
totalized means. For a causal interpretation use positive masses as in
the point-identification theorem below. -/
theorem tripleDifference_eq_iff (m : Model U) (r : Model V) (g b t : ℕ) (control : Cohort)
    (hBase : b < g) (hPost : g ≤ t) (hControl : UntreatedThrough control t)
    (hm : m.NoAnticipation) (hr : r.NoAnticipation) :
    m.observed.did (some g) control b t - r.observed.did (some g) control b t =
      m.att (some g) t - r.att (some g) t ↔
    m.trendBias (some g) control b t = r.trendBias (some g) control b t := by
  rw [m.did_eq_att_add_bias g b t control hBase hPost hControl hm,
    r.did_eq_att_add_bias g b t control hBase hPost hControl hr]
  constructor <;> intro h <;> linarith

/-- Point identification of the subgroup ATT contrast under common bias and
positive cell masses. The observed input consists of both subgroup moment laws.
Local contrast extension of Olden and Møen (2022), p. 537, equation (5.4). -/
theorem pointIdentified_tripleDifference (m : Model U) (r : Model V) (g b t : ℕ)
    (control : Cohort) (hBase : b < g) (hPost : g ≤ t) (hControl : UntreatedThrough control t)
    (hm : m.NoAnticipation) (hr : r.NoAnticipation)
    (hSupport : 0 < m.cohortMass (some g) ∧ 0 < m.cohortMass control ∧
      0 < r.cohortMass (some g) ∧ 0 < r.cohortMass control)
    (hBias : m.trendBias (some g) control b t = r.trendBias (some g) control b t) :
    Identification.PointIdentified
      (fun z : Model U × Model V =>
        z.1.NoAnticipation ∧ z.2.NoAnticipation ∧
        z.1.trendBias (some g) control b t = z.2.trendBias (some g) control b t ∧
        0 < z.1.cohortMass (some g) ∧ 0 < z.1.cohortMass control ∧
        0 < z.2.cohortMass (some g) ∧ 0 < z.2.cohortMass control)
      (fun z => (z.1.observed, z.2.observed))
      (fun z => z.1.att (some g) t - z.2.att (some g) t) (m.observed, r.observed) := by
  refine Identification.pointIdentified_of_constant (m,r) ⟨hm,hr,hBias,hSupport⟩ rfl
    (t := m.observed.did (some g) control b t - r.observed.did (some g) control b t) ?_
  rintro ⟨m',r'⟩ ⟨h₁,h₂,he,_⟩ ho
  obtain ⟨ho₁,ho₂⟩ := Prod.mk.inj ho
  change m'.att (some g) t - r'.att (some g) t = _
  rw [← (m'.tripleDifference_eq_iff r' g b t control hBase hPost hControl h₁ h₂).mpr he,
    ho₁, ho₂]

/-- Finite covariate standardization of the cohort-time contrast. Each row
is a stratum law. The supplied weights may be any fixed target weights.
Only strata with nonzero weights require the two cohorts and parallel trends.
This follows by summing the cohort-time identity. -/
theorem stratified_did_eq {X : Type*} [Fintype X] (m : X → Model U) (w : X → ℝ)
    (g b t : ℕ) (control : Cohort)
    (hBase : b < g) (hPost : g ≤ t) (hControl : UntreatedThrough control t)
    (hc : ∀ x, w x ≠ 0 → (m x).CohortTimeAdmissible g b t control) :
    ∑ x, w x * (m x).observed.did (some g) control b t =
      ∑ x, w x * (m x).att (some g) t := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : w x = 0
  · simp [h]
  obtain ⟨hn,hp,ho⟩ := hc x h
  rw [(m x).cohortTime_eq_att g b t control hBase hPost hControl hn hp ho]

end Econometrics.Causal.StaggeredDiD.Model
