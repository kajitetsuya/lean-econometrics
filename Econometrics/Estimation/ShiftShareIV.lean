module

public import Econometrics.Estimation.FrischWaughLovell
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Weighted shift-share IV and its shock regression

A deterministic finite version of Borusyak, Hull, and Jaravel (2022), Proposition 1.
Weights are normalized, the shares are complete, and zero-mass shocks contribute zero.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Econometrics.Estimation.ShiftShareIV

structure Design (I J : Type*) [Fintype I] [Fintype J] where
  weight : I → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  share : I → J → ℝ
  share_nonneg : ∀ i j, 0 ≤ share i j
  share_sum : ∀ i, ∑ j, share i j = 1

namespace Design

variable {I J : Type*} [Fintype I] [Fintype J]

def instrument (d : Design I J) (g : J → ℝ) (i : I) : ℝ :=
  ∑ j, d.share i j * g j

def shockMass (d : Design I J) (j : J) : ℝ :=
  ∑ i, d.weight i * d.share i j

noncomputable def shockAverage (d : Design I J) (v : I → ℝ) (j : J) : ℝ :=
  (∑ i, d.weight i * d.share i j * v i) / d.shockMass j

def unitMoment (d : Design I J) (g : J → ℝ) (v : I → ℝ) : ℝ :=
  ∑ i, d.weight i * d.instrument g i * v i

noncomputable def shockMoment (d : Design I J) (g : J → ℝ) (v : I → ℝ) : ℝ :=
  ∑ j, d.shockMass j * g j * d.shockAverage v j

theorem shockMass_mul_average (d : Design I J) (v : I → ℝ) (j : J) :
    d.shockMass j * d.shockAverage v j = ∑ i, d.weight i * d.share i j * v i := by
  classical
  by_cases h : d.shockMass j = 0
  · have hz (i : I) : d.weight i * d.share i j = 0 := by
      have hle : d.weight i * d.share i j ≤ d.shockMass j :=
        Finset.single_le_sum (fun k _ => mul_nonneg (d.weight_nonneg k) (d.share_nonneg k j))
          (Finset.mem_univ i)
      exact le_antisymm (h ▸ hle) (mul_nonneg (d.weight_nonneg i) (d.share_nonneg i j))
    simp [h, hz]
  · exact mul_div_cancel₀ _ h

theorem unitMoment_eq_shockMoment (d : Design I J) (g : J → ℝ) (v : I → ℝ) :
    d.unitMoment g v = d.shockMoment g v := by
  unfold unitMoment shockMoment instrument
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = g j * (∑ i, d.weight i * d.share i j * v i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← d.shockMass_mul_average v j]; ring

theorem sum_shockMass_mul_average (d : Design I J) (v : I → ℝ) :
    (∑ j, d.shockMass j * d.shockAverage v j) = ∑ i, d.weight i * v i := by
  simp_rw [d.shockMass_mul_average]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, d.share_sum, mul_one]

theorem sum_shockMass (d : Design I J) : (∑ j, d.shockMass j) = 1 := by
  unfold shockMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, d.share_sum, mul_one]
  exact d.weight_sum

variable {K : Type*} [Fintype K] [DecidableEq K] [DecidableEq I]

noncomputable def sqrtWeights (d : Design I J) : Matrix I I ℝ :=
  Matrix.diagonal fun i => Real.sqrt (d.weight i)

noncomputable def weightedControls (d : Design I J) (C : Matrix I K ℝ) : Matrix I K ℝ :=
  d.sqrtWeights * C

/-- The raw-scale residual from least squares on square-root-weighted observations. -/
noncomputable def residual (d : Design I J) (C : Matrix I K ℝ) (v : I → ℝ) : I → ℝ :=
  v - C *ᵥ leastSquares (d.weightedControls C) (d.sqrtWeights *ᵥ v)

theorem weighted_residual (d : Design I J) (C : Matrix I K ℝ) (v : I → ℝ) :
    d.sqrtWeights *ᵥ d.residual C v =
      residualizer (d.weightedControls C) *ᵥ (d.sqrtWeights *ᵥ v) := by
  rw [residual, Matrix.mulVec_sub, Matrix.mulVec_mulVec, residualizer_mulVec]
  rfl

private theorem weighted_dot (d : Design I J) (a b : I → ℝ) :
    (d.sqrtWeights *ᵥ a) ⬝ᵥ (d.sqrtWeights *ᵥ b) = ∑ i, d.weight i * a i * b i := by
  unfold sqrtWeights
  simp only [Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := Real.sq_sqrt (d.weight_nonneg i)
  calc
    _ = Real.sqrt (d.weight i) ^ 2 * a i * b i := by ring
    _ = _ := by rw [hs]

/-- A weighted least-squares residual is orthogonal to any linear combination of controls. -/
theorem weighted_orthogonality (d : Design I J) (C : Matrix I K ℝ)
    (hC : Function.Injective (d.weightedControls C).mulVec) (v : I → ℝ) (b : K → ℝ) :
    (∑ i, d.weight i * (C *ᵥ b) i * d.residual C v i) = 0 := by
  rw [← d.weighted_dot, Matrix.mulVec_mulVec, d.weighted_residual]
  exact dotProduct_controls_residualized (d.weightedControls C) hC b (d.sqrtWeights *ᵥ v)

/-- An intercept in the control span makes the residual have zero weighted mean. -/
theorem weighted_mean_residual_eq_zero (d : Design I J) (C : Matrix I K ℝ)
    (hC : Function.Injective (d.weightedControls C).mulVec)
    (hIntercept : ∃ b : K → ℝ, C *ᵥ b = fun _ => 1) (v : I → ℝ) :
    (∑ i, d.weight i * d.residual C v i) = 0 := by
  obtain ⟨b, hb⟩ := hIntercept
  simpa only [hb, mul_one] using d.weighted_orthogonality C hC v b

theorem residualized_instrument_moment (d : Design I J) (C : Matrix I K ℝ)
    (hC : Function.Injective (d.weightedControls C).mulVec) (g : J → ℝ) (v : I → ℝ) :
    (∑ i, d.weight i * d.residual C (d.instrument g) i * d.residual C v i) =
      d.unitMoment g (d.residual C v) := by
  unfold unitMoment
  have h := d.weighted_orthogonality C hC v
    (leastSquares (d.weightedControls C) (d.sqrtWeights *ᵥ d.instrument g))
  rw [show d.residual C (d.instrument g) =
    d.instrument g - C *ᵥ leastSquares (d.weightedControls C) (d.sqrtWeights *ᵥ d.instrument g) from rfl]
  simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h, sub_zero]

def shockWeightedMean (d : Design I J) (v : J → ℝ) : ℝ :=
  ∑ j, d.shockMass j * v j

/-- The shock-level weighted cross moment with both variables centered for an intercept. -/
def centeredShockMoment (d : Design I J) (g v : J → ℝ) : ℝ :=
  ∑ j, d.shockMass j * (g j - d.shockWeightedMean g) * (v j - d.shockWeightedMean v)

theorem centeredShockMoment_residual_eq_unitMoment (d : Design I J) (C : Matrix I K ℝ)
    (hC : Function.Injective (d.weightedControls C).mulVec)
    (hIntercept : ∃ b : K → ℝ, C *ᵥ b = fun _ => 1) (g : J → ℝ) (v : I → ℝ) :
    d.centeredShockMoment g (d.shockAverage (d.residual C v)) =
      d.unitMoment g (d.residual C v) := by
  have hmean : d.shockWeightedMean (d.shockAverage (d.residual C v)) = 0 := by
    unfold shockWeightedMean
    rw [d.sum_shockMass_mul_average, d.weighted_mean_residual_eq_zero C hC hIntercept v]
  rw [d.unitMoment_eq_shockMoment]
  unfold centeredShockMoment shockMoment
  simp only [hmean, sub_zero, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hcenter :
      (∑ j, d.shockMass j * d.shockWeightedMean g * d.shockAverage (d.residual C v) j) = 0 := by
    calc
      _ = d.shockWeightedMean g * d.shockWeightedMean (d.shockAverage (d.residual C v)) := by
        unfold shockWeightedMean
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hmean, mul_zero]
  rw [hcenter, sub_zero]

/-- The weighted unit IV coefficient with controls, using a residualized instrument. -/
noncomputable def unitIV (d : Design I J) (C : Matrix I K ℝ) (g : J → ℝ) (x y : I → ℝ) : ℝ :=
  (∑ i, d.weight i * d.residual C (d.instrument g) i * d.residual C y i) /
    (∑ i, d.weight i * d.residual C (d.instrument g) i * d.residual C x i)

/-- The shock IV slope from the two centered cross moments of an intercept regression. -/
noncomputable def shockIV (d : Design I J) (C : Matrix I K ℝ) (g : J → ℝ) (x y : I → ℝ) : ℝ :=
  d.centeredShockMoment g (d.shockAverage (d.residual C y)) /
    d.centeredShockMoment g (d.shockAverage (d.residual C x))

/-- With a nonzero unit first stage, unit IV and the intercept shock IV regression have
the same coefficient and the shock regression is also well-defined. -/
theorem unitIV_eq_shockIV (d : Design I J) (C : Matrix I K ℝ)
    (hC : Function.Injective (d.weightedControls C).mulVec)
    (hIntercept : ∃ b : K → ℝ, C *ᵥ b = fun _ => 1) (g : J → ℝ) (x y : I → ℝ)
    (hStage : d.unitMoment g (d.residual C x) ≠ 0) :
    d.centeredShockMoment g (d.shockAverage (d.residual C x)) ≠ 0 ∧
      d.unitIV C g x y = d.shockIV C g x y := by
  have hX := d.centeredShockMoment_residual_eq_unitMoment C hC hIntercept g x
  have hY := d.centeredShockMoment_residual_eq_unitMoment C hC hIntercept g y
  refine ⟨hX ▸ hStage, ?_⟩
  unfold unitIV shockIV
  rw [d.residualized_instrument_moment C hC g y, d.residualized_instrument_moment C hC g x,
    hX, hY]

end Design

end Econometrics.Estimation.ShiftShareIV
