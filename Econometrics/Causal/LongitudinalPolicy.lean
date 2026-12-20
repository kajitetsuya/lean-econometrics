module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite longitudinal policy values

A latent response type encodes the covariate and terminal response under
each past action history. Assignment at a decision depends on recorded
history and the current covariate. Policies replace this assignment law.
Histories store the most recent covariate and action pair first.
-/

@[expose] public section

open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.LongitudinalPolicy

abbrev History (X A : Type*) := List (X × A)

variable {X A Y U : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype U]

/-- A sequentially randomized assignment law, adapted to the observed history. -/
structure Rule (X A : Type*) [Fintype A] where
  weight : History X A → X → A → ℝ
  nonneg : ∀ h x a, 0 ≤ weight h x a
  normalized : ∀ h x, (∑ a, weight h x a) = 1

/-- Structural responses under any history and the naturally assigned action law. -/
structure Model (X A Y U : Type*) [Fintype A] [Fintype U] where
  mass : U → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  normalized : (∑ u, mass u) = 1
  nextCovariate : U → History X A → X
  terminal : U → History X A → Y
  natural : Rule X A

/-- The product of assignment probabilities along a covariate-action history. -/
def pathWeight (π : Rule X A) : History X A → ℝ
  | [] => 1
  | (x,a) :: h => pathWeight π h * π.weight h x a

omit [Fintype X] in
theorem pathWeight_nonneg (π : Rule X A) (h : History X A) : 0 ≤ pathWeight π h := by
  induction h with
  | nil => exact zero_le_one
  | cons xa h ih =>
      cases xa with
      | mk x a => exact mul_nonneg ih (π.nonneg h x a)

namespace Model

/-- The response-type mass at a specified history before multiplying in the
action likelihood along that history. -/
noncomputable def compatibleMass (p : Model X A Y U) : History X A → U → ℝ :=
  fun h u => by
    classical
    exact h.rec (p.mass u) fun xa past mass =>
      if p.nextCovariate u past = xa.1 then mass else 0

omit [Fintype X] [Fintype Y] in
open Classical in
theorem compatibleMass_cons (p : Model X A Y U) (x : X) (a : A) (h : History X A) (u : U) :
    p.compatibleMass ((x,a)::h) u = if p.nextCovariate u h = x then p.compatibleMass h u else 0 := by
  classical
  rfl

omit [Fintype X] [Fintype Y] in
theorem compatibleMass_nonneg (p : Model X A Y U) (h : History X A) (u : U) :
    0 ≤ p.compatibleMass h u := by
  classical
  induction h with
  | nil => exact p.nonneg u
  | cons xa h ih =>
      rcases xa with ⟨x,a⟩
      rw [p.compatibleMass_cons]
      split <;> first | exact ih | exact le_rfl

/-- Latent mass agreeing with the covariate history. -/
noncomputable def baseMass (p : Model X A Y U) (h : History X A) : ℝ :=
  ∑ u, p.compatibleMass h u

/-- Latent mass agreeing with the history and a proposed next covariate. -/
noncomputable def baseNext (p : Model X A Y U) (h : History X A) (x : X) : ℝ := by
  classical
  exact ∑ u, if p.nextCovariate u h = x then p.compatibleMass h u else 0

omit [Fintype X] [Fintype Y] in
theorem baseMass_cons (p : Model X A Y U) (x : X) (a : A) (h : History X A) :
    p.baseMass ((x,a)::h) = p.baseNext h x := by
  classical
  simp only [baseMass, baseNext, p.compatibleMass_cons]

omit [Fintype X] [Fintype Y] in
theorem baseNext_nonneg (p : Model X A Y U) (h : History X A) (x : X) :
    0 ≤ p.baseNext h x := by
  classical
  unfold baseNext
  exact Finset.sum_nonneg fun u _ => by
    split <;> first | exact p.compatibleMass_nonneg h u | exact le_rfl

omit [Fintype X] [Fintype Y] in
theorem baseNext_le (p : Model X A Y U) (h : History X A) (x : X) :
    p.baseNext h x ≤ p.baseMass h := by
  classical
  unfold baseNext baseMass
  exact Finset.sum_le_sum fun u _ => by
    split
    · exact le_rfl
    · exact p.compatibleMass_nonneg h u

omit [Fintype Y] in
theorem sum_baseNext (p : Model X A Y U) (h : History X A) :
    (∑ x, p.baseNext h x) = p.baseMass h := by
  classical
  unfold baseNext baseMass
  rw [Finset.sum_comm]
  simp

/-- Probability of a recorded history under a specified intervention. -/
noncomputable def historyMass (p : Model X A Y U) (π : Rule X A) (h : History X A) : ℝ :=
  pathWeight π h * p.baseMass h

omit [Fintype Y] in
/-- The outgoing history probabilities sum to the incoming history probability. -/
theorem historyMass_split (p : Model X A Y U) (π : Rule X A) (h : History X A) :
    (∑ x, ∑ a, p.historyMass π ((x,a)::h)) = p.historyMass π h := by
  have hsum (x : X) : (∑ a, p.historyMass π ((x,a)::h)) =
      pathWeight π h * p.baseNext h x := by
    unfold historyMass
    simp only [pathWeight, p.baseMass_cons]
    simp_rw [mul_assoc, mul_comm (π.weight h x _) (p.baseNext h x), ← mul_assoc]
    rw [← Finset.mul_sum, π.normalized, mul_one]
  simp_rw [hsum]
  rw [← Finset.mul_sum, p.sum_baseNext]
  rfl

/-- The observable unconditional terminal outcome moment on one history. -/
noncomputable def outcomeMoment (p : Model X A Y U) (π : Rule X A)
    (f : Y → ℝ) (h : History X A) : ℝ :=
  pathWeight π h * ∑ u, p.compatibleMass h u * f (p.terminal u h)

/-- The observable history probabilities, next-covariate joint probabilities and
terminal outcome moments under the natural assignment. -/
noncomputable def observation (p : Model X A Y U) (f : Y → ℝ) :
    (History X A → ℝ) × (History X A → X → ℝ) × (History X A → ℝ) :=
  (p.historyMass p.natural, (fun h x => pathWeight p.natural h * p.baseNext h x),
    p.outcomeMoment p.natural f)

/-- Positivity on the actions the policy can take at a reachable history and
next-covariate cell. -/
def Overlap (p : Model X A Y U) (π : Rule X A) (T : ℕ) : Prop :=
  ∀ h x a, h.length < T → 0 < p.historyMass π h → 0 < p.baseNext h x → 0 < π.weight h x a →
    0 < p.natural.weight h x a

omit [Fintype X] [Fintype Y] in
theorem natural_pos_of_policy_pos (p : Model X A Y U) (π : Rule X A) {T : ℕ} (ho : p.Overlap π T)
    (h : History X A) (ht : h.length ≤ T) (hp : 0 < p.historyMass π h) : 0 < p.historyMass p.natural h := by
  induction h with
  | nil => exact hp
  | cons xa h ih =>
      rcases xa with ⟨x,a⟩
      have hlen : h.length < T := Nat.lt_of_succ_le ht
      have hPath : 0 ≤ pathWeight π h := pathWeight_nonneg _ _
      have hNext : 0 ≤ p.baseNext h x := p.baseNext_nonneg h x
      have hπ : 0 ≤ π.weight h x a := π.nonneg h x a
      change 0 < (pathWeight π h * π.weight h x a) * p.baseMass ((x,a)::h) at hp
      rw [p.baseMass_cons] at hp
      have hNextPos : 0 < p.baseNext h x :=
        lt_of_le_of_ne hNext (fun hz => by simp [← hz] at hp)
      have hPathPos : 0 < pathWeight π h :=
        lt_of_le_of_ne hPath (fun hz => by simp [← hz] at hp)
      have hπPos : 0 < π.weight h x a :=
        lt_of_le_of_ne hπ (fun hz => by simp [← hz] at hp)
      have hp0 : 0 < p.historyMass π h :=
        mul_pos hPathPos (hNextPos.trans_le (p.baseNext_le h x))
      have hn : 0 < p.historyMass p.natural h := ih hlen.le hp0
      have hnp : 0 < pathWeight p.natural h := by
        apply lt_of_le_of_ne (pathWeight_nonneg _ _)
        intro hz
        simp [historyMass,← hz] at hn
      change 0 < (pathWeight p.natural h * p.natural.weight h x a) * p.baseMass ((x,a)::h)
      rw [p.baseMass_cons]
      exact mul_pos (mul_pos hnp (ho h x a hlen hp0 hNextPos hπPos)) hNextPos

omit [Fintype X] [Fintype Y] in
/-- The one-step change of assignment uses an observed conditional covariate
probability and the intervention action probability. -/
theorem historyMass_cons (p : Model X A Y U) (π : Rule X A) {T : ℕ} (ho : p.Overlap π T)
    (f : Y → ℝ) (h : History X A) (ht : h.length < T) (x : X) (a : A) :
    p.historyMass π ((x,a)::h) =
      p.historyMass π h * ((p.observation f).2.1 h x / (p.observation f).1 h) *
        π.weight h x a := by
  by_cases hπ : pathWeight π h = 0
  · simp [historyMass,pathWeight,hπ]
  by_cases hb : p.baseMass h = 0
  · have hz : p.baseNext h x = 0 :=
      le_antisymm (hb ▸ p.baseNext_le h x) (p.baseNext_nonneg h x)
    simp [historyMass,pathWeight,hb,p.baseMass_cons,hz]
  have hbp : 0 < p.baseMass h := lt_of_le_of_ne
    ((p.baseNext_nonneg h x).trans (p.baseNext_le h x)) (Ne.symm hb)
  have hp : 0 < p.historyMass π h :=
    mul_pos (lt_of_le_of_ne (pathWeight_nonneg π h) (Ne.symm hπ)) hbp
  have hn := p.natural_pos_of_policy_pos π ho h ht.le hp
  have hnp : pathWeight p.natural h ≠ 0 := by
    intro hz
    simp [historyMass,hz] at hn
  change pathWeight π h * π.weight h x a * p.baseMass ((x,a)::h) =
    pathWeight π h * p.baseMass h *
      ((pathWeight p.natural h * p.baseNext h x) / (pathWeight p.natural h * p.baseMass h)) *
      π.weight h x a
  rw [p.baseMass_cons]
  field_simp

/-- The observed-data g-formula for the probability of one history. -/
noncomputable def gHistory (π : Rule X A) (pastMass : History X A → ℝ)
    (next : History X A → X → ℝ) : History X A → ℝ
  | [] => 1
  | (x,a)::h => gHistory π pastMass next h * (next h x / pastMass h) * π.weight h x a

omit [Fintype X] [Fintype Y] in
theorem historyMass_eq_gHistory (p : Model X A Y U) (π : Rule X A) {T : ℕ} (ho : p.Overlap π T)
    (f : Y → ℝ) (h : History X A) (ht : h.length ≤ T) :
    p.historyMass π h = gHistory π (p.observation f).1 (p.observation f).2.1 h := by
  induction h with
  | nil =>
      change 1 * (∑ u, p.mass u) = _
      simp [p.normalized,gHistory]
  | cons xa h ih =>
      rcases xa with ⟨x,a⟩
      have hlen : h.length < T := Nat.lt_of_succ_le ht
      rw [p.historyMass_cons π ho f h hlen, ih hlen.le]
      rfl

/-- The terminal outcome g-formula at one covariate-action history. -/
theorem outcomeMoment_eq_gFormula (p : Model X A Y U) (π : Rule X A) {T : ℕ} (ho : p.Overlap π T)
    (f : Y → ℝ) (h : History X A) (ht : h.length ≤ T) :
    p.outcomeMoment π f h =
      gHistory π (p.observation f).1 (p.observation f).2.1 h *
        ((p.observation f).2.2 h / (p.observation f).1 h) := by
  rw [← p.historyMass_eq_gHistory π ho f h ht]
  by_cases hπ : pathWeight π h = 0
  · simp [outcomeMoment,historyMass,hπ]
  by_cases hz : p.baseMass h = 0
  · have hp (u : U) : p.compatibleMass h u = 0 := by
      classical
      apply le_antisymm _ (p.compatibleMass_nonneg h u)
      rw [← hz]
      exact Finset.single_le_sum (fun i _ => p.compatibleMass_nonneg h i) (Finset.mem_univ u)
    simp [outcomeMoment,historyMass,hz,hp]
  have hn : 0 < p.historyMass p.natural h :=
    p.natural_pos_of_policy_pos π ho h ht (by
      apply mul_pos (lt_of_le_of_ne (pathWeight_nonneg π h) (Ne.symm hπ))
      exact lt_of_le_of_ne (Finset.sum_nonneg fun u _ => p.compatibleMass_nonneg h u) (Ne.symm hz))
  have hn' : pathWeight p.natural h ≠ 0 := by
    intro hz'
    simp [historyMass,hz'] at hn
  change pathWeight π h * (∑ u, p.compatibleMass h u * f (p.terminal u h)) =
    pathWeight π h * p.baseMass h *
      ((pathWeight p.natural h * (∑ u, p.compatibleMass h u * f (p.terminal u h))) /
        (pathWeight p.natural h * p.baseMass h))
  field_simp

/-- At one decision the formula is ordinary covariate standardization of the
observed arm outcome on the policy support. -/
theorem oneDecision_eq_standardized (p : Model X A Y U) (π : Rule X A)
    (f : Y → ℝ) (ho : p.Overlap π 1) (x : X) (a : A) :
    p.outcomeMoment π f [(x,a)] =
      (p.observation f).2.1 [] x * π.weight [] x a *
        ((p.observation f).2.2 [(x,a)] / (p.observation f).1 [(x,a)]) := by
  rw [p.outcomeMoment_eq_gFormula π ho f _ (by simp)]
  have hz : (p.observation f).1 [] = 1 := by
    change 1 * (∑ u, p.mass u) = 1
    simp [p.normalized]
  simp [gHistory,hz]

/-- Integrate over all histories by adjoining each admissible covariate/action pair. -/
def sumHistories : ℕ → (History X A → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => sumHistories n (fun h => ∑ x, ∑ a, f ((x,a)::h))

theorem sumHistories_eq_sum_ofFn (T : ℕ) (f : History X A → ℝ) :
    sumHistories T f = ∑ h : Fin T → X × A, f (List.ofFn h) := by
  induction T generalizing f with
  | zero =>
      simp only [sumHistories, List.ofFn_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, pow_zero, one_nsmul]
  | succ n ih =>
      rw [sumHistories, ih]
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => X × A)
      calc
        (∑ h : Fin n → X × A, ∑ x, ∑ a, f ((x,a) :: List.ofFn h)) =
            ∑ h : Fin n → X × A, ∑ p : X × A, f (p :: List.ofFn h) := by
          simp only [Fintype.sum_prod_type]
        _ = ∑ p : X × A, ∑ h : Fin n → X × A, f (p :: List.ofFn h) :=
          Finset.sum_comm
        _ = ∑ z : (X × A) × (Fin n → X × A), f (List.ofFn (e z)) := by
          simp only [Fintype.sum_prod_type]
          simp [e, Fin.consEquiv]
        _ = ∑ h : Fin (n + 1) → X × A, f (List.ofFn h) :=
          Equiv.sum_comp e (fun h => f (List.ofFn h))

/-- The finite horizon policy value sums over all histories of length T. -/
noncomputable def value (p : Model X A Y U) (π : Rule X A)
    (f : Y → ℝ) (T : ℕ) : ℝ := ∑ h : Fin T → X × A, p.outcomeMoment π f (List.ofFn h)

omit [Fintype Y] in
theorem value_eq_sumHistories (p : Model X A Y U) (π : Rule X A) (f : Y → ℝ) (T : ℕ) :
    p.value π f T = sumHistories T (p.outcomeMoment π f) :=
  (sumHistories_eq_sum_ofFn T _).symm

/-- A horizon-T observation keeps the prefix probabilities, the next-covariate
law through the last decision, and terminal moments only at the final date. -/
noncomputable def observationAt (p : Model X A Y U) (f : Y → ℝ) (T : ℕ) :
    (History X A → ℝ) × (History X A → X → ℝ) × (History X A → ℝ) :=
  (fun h => if h.length ≤ T then (p.observation f).1 h else 0,
    fun h x => if h.length < T then (p.observation f).2.1 h x else 0,
    fun h => if h.length = T then (p.observation f).2.2 h else 0)

omit [Fintype X] [Fintype Y] in
theorem gHistory_observationAt_eq (p : Model X A Y U) (π : Rule X A)
    (f : Y → ℝ) (T : ℕ) (h : History X A) (ht : h.length ≤ T) :
    gHistory π (p.observationAt f T).1 (p.observationAt f T).2.1 h =
      gHistory π (p.observation f).1 (p.observation f).2.1 h := by
  induction h with
  | nil => rfl
  | cons xa h ih =>
      rcases xa with ⟨x,a⟩
      have hlen : h.length < T := Nat.lt_of_succ_le ht
      rw [gHistory, gHistory, ih hlen.le]
      simp only [observationAt, ite_eq_left hlen.le, ite_eq_left hlen]

/-- The g-formula is a function of the observed prefix cells and terminal moments. -/
noncomputable def gValue (π : Rule X A) (T : ℕ)
    (obs : (History X A → ℝ) × (History X A → X → ℝ) × (History X A → ℝ)) : ℝ :=
  ∑ h : Fin T → X × A, gHistory π obs.1 obs.2.1 (List.ofFn h) *
    (obs.2.2 (List.ofFn h) / obs.1 (List.ofFn h))

theorem value_eq_gValue (p : Model X A Y U) (π : Rule X A)
    (f : Y → ℝ) (T : ℕ) (ho : p.Overlap π T) :
    p.value π f T = gValue π T (p.observationAt f T) := by
  unfold value gValue
  apply Finset.sum_congr rfl
  intro h _
  have hs : (List.ofFn h).length = T := by simp
  rw [p.outcomeMoment_eq_gFormula π ho f _ hs.le,
    p.gHistory_observationAt_eq π f T _ hs.le]
  simp [observationAt, hs]

/-- The observed-data functional reproduces the finite horizon value. -/
theorem pointIdentified_value (p : Model X A Y U) (π : Rule X A)
    (f : Y → ℝ) (T : ℕ) (ho : p.Overlap π T) :
    PointIdentified (fun q : Model X A Y U => q.Overlap π T) (fun q => q.observationAt f T)
      (fun q => q.value π f T) (p.observationAt f T) := by
  refine pointIdentified_of_constant p ho rfl (t := gValue π T (p.observationAt f T)) ?_
  intro q hq heq
  rw [q.value_eq_gValue π f T hq, heq]

end Model
end Econometrics.Causal.LongitudinalPolicy
