module

public import Econometrics.Causal.BinaryIVBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# A sharp nontrivial binary-IV interval
-/

open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.BinaryIVBounds.Examples

noncomputable section

private def untreatedRow (d y : Bool) : ℝ :=
  if d = false ∧ y = false then 1 else 0

/-- The control arm is always untreated with outcome zero. The encouragement arm puts equal
mass on the untreated cell with outcome zero and the treated cell with outcome one. -/
public def trialTable (z d y : Bool) : ℝ :=
  if z then (if d = y then 1 / 2 else 0) else untreatedRow d y

/-- Both arms are untreated, but the outcome in the encouragement arm is one. -/
public def incompatibleTable (z d y : Bool) : ℝ :=
  if z then (if d = false ∧ y = true then 1 else 0) else untreatedRow d y

/-- The complier mass stays at one half. A mean effect of p assigns mass p minus one half
to never-takers with an unseen treated outcome of one. -/
private def witnessMass (p : ℝ) (t : ResponseType) : ℝ :=
  if t = (false, true, false, true) then 1 / 2
  else if t = (false, false, false, true) then p - 1 / 2
  else if t = (false, false, false, false) then 1 - p
  else 0

private theorem witness_simplex (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Simplex (witnessMass p) := by
  constructor
  · intro t
    unfold witnessMass
    split
    · norm_num
    · split
      · exact sub_nonneg.mpr hp.1
      · split
        · exact sub_nonneg.mpr hp.2
        · exact le_rfl
  · norm_num [witnessMass, Fintype.sum_prod_type, Fintype.sum_bool]

private theorem witness_observed (p : ℝ) : observed (witnessMass p) = trialTable := by
  funext z d y
  cases z <;> cases d <;> cases y <;>
    norm_num [observed, receipt, outcome, witnessMass, trialTable, untreatedRow,
      Fintype.sum_prod_type, Fintype.sum_bool]

private theorem witness_ate (p : ℝ) : ate (witnessMass p) = p := by
  norm_num [ate, binaryValue, outcome, witnessMass, Fintype.sum_prod_type, Fintype.sum_bool]

private theorem witness_feasible (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    witnessMass p ∈ feasiblePolytope trialTable :=
  ⟨witness_simplex p hp, witness_observed p⟩

private theorem mass_zero_of_empty_cell (m : Mass) (hm : Simplex m) (t : ResponseType) (z : Bool)
    (empty : observed m z (receipt t z) (outcome t (receipt t z)) = 0) : m t = 0 := by
  unfold observed at empty
  let cellMass (u : ResponseType) := if receipt u z = receipt t z ∧
      outcome u (receipt u z) = outcome t (receipt t z) then m u else 0
  have hNonneg (u : ResponseType) : 0 ≤ cellMass u := by
    unfold cellMass
    split
    · exact hm.1 u
    · exact le_rfl
  have hle : cellMass t ≤ ∑ u, cellMass u :=
    Finset.single_le_sum (fun u _ => hNonneg u) (Finset.mem_univ t)
  change (∑ u, cellMass u) = 0 at empty
  rw [empty] at hle
  exact le_antisymm (by simpa [cellMass] using hle) (hm.1 t)

private theorem mass_zero_of_true_control_outcome (m : Mass) (hm : Simplex m)
    (controlRow : ∀ d y, observed m false d y = untreatedRow d y)
    (t : ResponseType) (hOutcome : outcome t false = true) : m t = 0 := by
  apply mass_zero_of_empty_cell m hm t false
  rw [controlRow]
  cases hReceipt : receipt t false <;> simp_all [untreatedRow]

/-- Any type that receives treatment in the control arm has zero mass in the trial. -/
public theorem trial_mass_zero_of_treated_in_control {m : Mass}
    (hm : Simplex m) (hObs : observed m = trialTable) (t : ResponseType)
    (hReceipt : receipt t false = true) : m t = 0 := by
  apply mass_zero_of_empty_cell m hm t false
  rw [hObs]
  simp [trialTable, untreatedRow, hReceipt]

private theorem direct_bounds (m : Mass) (hm : Simplex m) (hObs : observed m = trialTable) :
    ate m ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  constructor
  · have detected : observed m true true true = 1 / 2 := by rw [hObs]; rfl
    have controlRow (d y : Bool) : observed m false d y = untreatedRow d y := by rw [hObs]; rfl
    rw [← detected, observed, ate]
    refine Finset.sum_le_sum fun t _ => ?_
    have hNonneg := hm.1 t
    cases hControl : outcome t false
    · cases hReceipt : receipt t true <;> cases hTreated : outcome t true <;>
        simp_all [binaryValue]
    · simp [mass_zero_of_true_control_outcome m hm controlRow t hControl]
  · rw [← hm.2, ate]
    refine Finset.sum_le_sum fun t _ => ?_
    have hNonneg := hm.1 t
    cases hControl : outcome t false <;> cases hTreated : outcome t true <;>
      simp_all [binaryValue]

/-- The cell restrictions give the interval directly. The witness family realizes every
point of the interval, with a distinct mass distribution at either endpoint. -/
public theorem trial_ate_identifiedSet :
    identifiedSet Simplex observed ate trialTable = Set.Icc (1 / 2 : ℝ) 1 := by
  ext p
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨m, hm, hObs, rfl⟩
    exact direct_bounds m hm hObs
  · intro hp
    have hm := witness_feasible p hp
    exact ⟨witnessMass p, hm.1, hm.2, witness_ate p⟩

/-- Three explicit allocations attain both extrema and the interior effect of three quarters. -/
example :
    (witnessMass (1 / 2) ∈ feasiblePolytope trialTable ∧ ate (witnessMass (1 / 2)) = 1 / 2) ∧
    (witnessMass 1 ∈ feasiblePolytope trialTable ∧ ate (witnessMass 1) = 1) ∧
    (witnessMass (3 / 4) ∈ feasiblePolytope trialTable ∧ ate (witnessMass (3 / 4)) = 3 / 4) := by
  have point (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
      witnessMass p ∈ feasiblePolytope trialTable ∧ ate (witnessMass p) = p :=
    ⟨witness_feasible p hp, witness_ate p⟩
  exact ⟨point (1 / 2) (by norm_num [Set.mem_Icc]), point 1 (by norm_num [Set.mem_Icc]),
    point (3 / 4) (by norm_num [Set.mem_Icc])⟩

/-- The trial table has a compatible law. -/
public theorem trial_feasible : (feasiblePolytope trialTable).Nonempty :=
  ⟨_, witness_feasible (1 / 2) (by norm_num [Set.mem_Icc])⟩

/-- The trial endpoints are the attained minimum and maximum of the feasible ATE program. -/
public theorem trial_ate_extrema :
    lower trialTable trial_feasible = 1 / 2 ∧ upper trialTable trial_feasible = 1 := by
  obtain ⟨a, ha, haLower⟩ := lower_attained trialTable trial_feasible
  obtain ⟨b, hb, hbUpper⟩ := upper_attained trialTable trial_feasible
  have hHalf := witness_feasible (1 / 2) (by norm_num [Set.mem_Icc])
  have hOne := witness_feasible 1 (by norm_num [Set.mem_Icc])
  constructor
  · refine le_antisymm ?_ (haLower ▸ (direct_bounds a ha.1 ha.2).1)
    simpa only [witness_ate] using lower_le_ate trialTable trial_feasible hHalf
  · refine le_antisymm (hbUpper ▸ (direct_bounds b hb.1 hb.2).2) ?_
    simpa only [witness_ate] using ate_le_upper trialTable trial_feasible hOne

/-- The incompatible table requires a change in the control outcome even though
every unit remains untreated. -/
public theorem incompatibleTable_infeasible : ¬ (feasiblePolytope incompatibleTable).Nonempty := by
  rintro ⟨m, hm, hObs⟩
  have controlRow (d y : Bool) : observed m false d y = untreatedRow d y := by rw [hObs]; rfl
  have detected : observed m true false true = 1 := by rw [hObs]; rfl
  have impossible : observed m true false true = 0 := by
    unfold observed
    apply Finset.sum_eq_zero
    intro t _
    split
    · rename_i h
      rw [mass_zero_of_true_control_outcome m hm controlRow t (by simpa [h.1] using h.2)]
    · rfl
  rw [impossible] at detected
  norm_num at detected

public theorem incompatible_ate_identifiedSet :
    identifiedSet Simplex observed ate incompatibleTable = ∅ :=
  identifiedSet_eq_empty_of_incompatible incompatibleTable incompatibleTable_infeasible

/-- The probability simplex allows a defier response type. -/
example :
    let m : Mass := fun t => if t = (true, false, false, true) then 1 else 0
    Simplex m ∧ m (true, false, false, true) = 1 := by
  dsimp
  refine ⟨⟨fun t => ?_, ?_⟩, by simp⟩
  · by_cases h : t = (true, false, false, true) <;> simp [h]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

end

end Econometrics.Causal.BinaryIVBounds.Examples
