import Econometrics

/-!
# Linear moment identification

The row matrix `[1, 1]` observes the sum of two unrestricted coefficients.
At an observed sum of one, the two coefficients can trade off. Changing the
target to `2β₁ + β₂` makes the same kernel direction affect the target.
In a second system two identical rows cannot produce different observations.
-/

open Econometrics.Identification

namespace Walkthrough.LinearIdentification

noncomputable def sumMoments : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ).mulVecLin

noncomputable def sumContrast : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0 : Fin 1)).comp sumMoments

def observedSum : Fin 1 → ℝ := ![1]

def leftSolution : Fin 2 → ℝ := ![1, 0]

def rightSolution : Fin 2 → ℝ := ![0, 1]

private theorem sumMoments_apply (β : Fin 2 → ℝ) (i : Fin 1) :
    sumMoments β i = β 0 + β 1 := by
  fin_cases i
  simp [sumMoments, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem leftSolution_solves : sumMoments leftSolution = observedSum := by
  ext i
  fin_cases i
  simp [sumMoments_apply, leftSolution, observedSum]

private theorem rightSolution_solves : sumMoments rightSolution = observedSum := by
  ext i
  fin_cases i
  simp [sumMoments_apply, rightSolution, observedSum]

/-- The two solutions have different first coordinates. -/
theorem first_coordinate_witnesses :
    sumMoments leftSolution = observedSum ∧ sumMoments rightSolution = observedSum ∧
      leftSolution 0 ≠ rightSolution 0 :=
  ⟨leftSolution_solves, rightSolution_solves, by simp [leftSolution, rightSolution]⟩

/-- All compatible coefficients differ from the left solution by a kernel element. -/
theorem sum_fiber_iff_sub_mem_ker (β : Fin 2 → ℝ) :
    sumMoments β = observedSum ↔ β - leftSolution ∈ sumMoments.ker :=
  linearMoment_eq_iff_sub_mem_ker sumMoments leftSolution_solves

/-- Every kernel shift of the left solution is attainable. -/
theorem sum_fiber_contains_shift {k : Fin 2 → ℝ} (hk : k ∈ sumMoments.ker) :
    leftSolution + k ∈ identifiedSet (fun _ => True) sumMoments id observedSum :=
  linearMoment_add_mem_ker sumMoments leftSolution_solves hk

private theorem witness_direction_mem_ker :
    rightSolution - leftSolution ∈ sumMoments.ker :=
  (sum_fiber_iff_sub_mem_ker rightSolution).mp rightSolution_solves

/-- A nonzero kernel direction witnesses the rank deficiency of the row matrix. -/
theorem sum_moments_ker_ne_bot : sumMoments.ker ≠ ⊥ := by
  intro hker
  have h := witness_direction_mem_ker
  rw [hker, Submodule.mem_bot, sub_eq_zero] at h
  exact first_coordinate_witnesses.2.2 (congrFun h.symm 0)

theorem first_coordinate_not_pointIdentified :
    ¬ PointIdentified (fun _ => True) sumMoments (fun β => β 0) observedSum :=
  not_pointIdentified_of_ne leftSolution rightSolution trivial leftSolution_solves
    trivial rightSolution_solves first_coordinate_witnesses.2.2

/-- The sum is point identified by kernel inclusion. -/
theorem sum_pointIdentified : PointIdentified (fun _ => True) sumMoments sumContrast observedSum := by
  apply (pointIdentified_linearMap_iff_ker_le sumMoments sumContrast leftSolution_solves).mpr
  intro k hk
  apply LinearMap.mem_ker.mpr
  change sumMoments k 0 = 0
  exact congrFun (LinearMap.mem_ker.mp hk) 0

theorem identifiedSet_sum_eq_singleton :
    identifiedSet (fun _ => True) sumMoments sumContrast observedSum = {(1 : ℝ)} := by
  obtain ⟨t, ht⟩ := sum_pointIdentified
  have hone : (1 : ℝ) ∈ identifiedSet (fun _ => True) sumMoments sumContrast observedSum :=
    mem_identifiedSet.mpr ⟨leftSolution, trivial, leftSolution_solves, congrFun leftSolution_solves 0⟩
  rw [ht] at hone
  rw [ht, (Set.mem_singleton_iff.mp hone).symm]

noncomputable def weightedContrast : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0 : Fin 1)).comp
    (!![2, 1] : Matrix (Fin 1) (Fin 2) ℝ).mulVecLin

private theorem weightedContrast_apply (β : Fin 2 → ℝ) :
    weightedContrast β = 2 * β 0 + β 1 := by
  simp [weightedContrast, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two solutions yield weighted contrast values of two and one. -/
theorem weighted_contrast_witnesses :
    (2 : ℝ) ∈ identifiedSet (fun _ => True) sumMoments weightedContrast observedSum ∧
      (1 : ℝ) ∈ identifiedSet (fun _ => True) sumMoments weightedContrast observedSum := by
  refine ⟨mem_identifiedSet.mpr ⟨leftSolution, trivial, leftSolution_solves, ?_⟩,
    mem_identifiedSet.mpr ⟨rightSolution, trivial, rightSolution_solves, ?_⟩⟩
  · simp [weightedContrast_apply, leftSolution]
  · simp [weightedContrast_apply, rightSolution]

/-- The weighted contrast fails the kernel inclusion that identified the sum. -/
theorem weighted_contrast_not_pointIdentified :
    ¬ PointIdentified (fun _ => True) sumMoments weightedContrast observedSum := by
  rw [pointIdentified_linearMap_iff_ker_le sumMoments weightedContrast leftSolution_solves]
  intro hker
  have h := LinearMap.mem_ker.mp (hker witness_direction_mem_ker)
  norm_num [weightedContrast_apply, leftSolution, rightSolution, Pi.sub_apply] at h

noncomputable def duplicateMoments : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin

def incompatibleObservation : Fin 2 → ℝ := ![0, 1]

private theorem duplicateMoments_apply (β : Fin 2 → ℝ) (i : Fin 2) :
    duplicateMoments β i = β 0 := by
  fin_cases i <;> simp [duplicateMoments, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem incompatible_observation_notMem_range : incompatibleObservation ∉ duplicateMoments.range := by
  rintro ⟨β, hβ⟩
  have hzero := congrFun hβ 0
  have hone := congrFun hβ 1
  change duplicateMoments β 0 = 0 at hzero
  change duplicateMoments β 1 = 1 at hone
  rw [duplicateMoments_apply] at hzero hone
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  exact hne (hzero.symm.trans hone)

/-- An impossible observation yields an empty identified set for every target. -/
theorem incompatible_identifiedSet_eq_empty {T : Type*} (target : (Fin 2 → ℝ) → T) :
    identifiedSet (fun _ => True) duplicateMoments target incompatibleObservation = ∅ :=
  identifiedSet_eq_empty_of_notMem_range duplicateMoments target incompatible_observation_notMem_range

theorem incompatible_not_pointIdentified {T : Type*} (target : (Fin 2 → ℝ) → T) :
    ¬ PointIdentified (fun _ => True) duplicateMoments target incompatibleObservation :=
  not_pointIdentified_of_empty fun β _ hβ => incompatible_observation_notMem_range ⟨β, hβ⟩

/-- Changing the contrast to the difference makes every real target attainable. -/
theorem difference_range :
    identifiedSet (fun _ => True) sumMoments (fun β => β 0 - β 1) observedSum = Set.univ := by
  apply Set.eq_univ_of_forall
  intro d
  refine ⟨![(1+d)/2, (1-d)/2], ⟨trivial, ?_⟩, ?_⟩
  · ext i
    fin_cases i
    simp [sumMoments_apply, observedSum]
    ring
  · simp
    ring

end Walkthrough.LinearIdentification
