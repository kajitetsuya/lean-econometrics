module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Finite-horizon vector autoregression

The initial state is specified. Centered innovations are modeled as vectors with components
in a real inner product space, e.g. the centered subspace of real L². They are orthogonal
across dates and may have arbitrary contemporaneous cross-covariances. The linear forecast
from the initial state uses zero future innovations. Conditional forecast interpretations
require a conditional-mean assumption on innovations.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Econometrics.Statistics

variable {d H : Type*} [Fintype d] [DecidableEq d]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Matrix action on a vector of centered square-integrable random variables. -/
noncomputable def varMatrixAction (A : Matrix d d ℝ) (x : d → H) (i : d) : H :=
  ∑ j, A i j • x j

/-- The linear forecast given the specified initial state. -/
noncomputable def varLinearForecast (A : Matrix d d ℝ) (x : d → ℝ) (h : ℕ) : d → ℝ :=
  (A ^ h) *ᵥ x

/-- Finite-horizon forecast error, with the latest innovation indexed first. -/
noncomputable def varForecastError (A : Matrix d d ℝ) (innovation : ℕ → d → H)
    (h : ℕ) (i : d) : H :=
  ∑ k ∈ Finset.range h, varMatrixAction (A ^ k) (innovation (h - 1 - k)) i

/-- Realized state is the linear forecast plus the accumulated innovations. -/
noncomputable def varRealizedState (A : Matrix d d ℝ) (x : d → ℝ)
    (innovation : ℕ → d → H) (unit : H) (h : ℕ) (i : d) : H :=
  varLinearForecast A x h i • unit + varForecastError A innovation h i

theorem varMatrixAction_one (x : d → H) : varMatrixAction (1 : Matrix d d ℝ) x = x := by
  ext i
  simp [varMatrixAction, Matrix.one_apply]

omit [DecidableEq d] in
theorem varMatrixAction_mul (A B : Matrix d d ℝ) (x : d → H) :
    varMatrixAction (A * B) x = varMatrixAction A (varMatrixAction B x) := by
  ext i
  simp only [varMatrixAction, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem varForecastError_succ (A : Matrix d d ℝ) (innovation : ℕ → d → H) (h : ℕ) :
    varForecastError A innovation (h + 1) =
      innovation h + varMatrixAction A (varForecastError A innovation h) := by
  ext i
  simp only [varForecastError, Finset.sum_range_succ', Nat.add_sub_cancel,
    Nat.sub_zero, pow_zero, varMatrixAction_one, Pi.add_apply]
  rw [add_comm]
  congr 1
  conv_rhs =>
    unfold varMatrixAction varForecastError
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have heq : h - (k + 1) = h - 1 - k := by omega
  rw [heq, pow_succ', varMatrixAction_mul]
  rfl

theorem varRealizedState_zero (A : Matrix d d ℝ) (x : d → ℝ)
    (innovation : ℕ → d → H) (unit : H) (i : d) :
    varRealizedState A x innovation unit 0 i = x i • unit := by
  simp [varRealizedState, varLinearForecast, varForecastError]

theorem varRealizedState_succ (A : Matrix d d ℝ) (x : d → ℝ)
    (innovation : ℕ → d → H) (unit : H) (h : ℕ) (i : d) :
    varRealizedState A x innovation unit (h + 1) i =
      varMatrixAction A (varRealizedState A x innovation unit h) i + innovation h i := by
  unfold varRealizedState varLinearForecast
  rw [varForecastError_succ, pow_succ', ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, varMatrixAction, smul_add, Finset.sum_add_distrib, smul_smul]
  rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
  abel

/-- The covariance of the finite-horizon error is the sum of transformed innovation
covariances. The covariance at each date is the same matrix Σ. -/
theorem inner_varForecastError (A : Matrix d d ℝ) (innovation : ℕ → d → H)
    (sigma : Matrix d d ℝ)
    (covariance : ∀ s t i j, ⟪innovation s i, innovation t j⟫ = if s = t then sigma i j else 0)
    (h : ℕ) (i j : d) :
    ⟪varForecastError A innovation h i, varForecastError A innovation h j⟫ =
      ∑ k ∈ Finset.range h, (A ^ k * sigma * (A ^ k)ᵀ) i j := by
  simp only [varForecastError, sum_inner]
  simp only [inner_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single k]
  · simp only [varMatrixAction, sum_inner]
    simp only [inner_sum, real_inner_smul_left,
      real_inner_smul_right, covariance, ite_true, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · intro l hl hne
    have hk' := Finset.mem_range.mp hk
    have hl' := Finset.mem_range.mp hl
    have dates : h - 1 - k ≠ h - 1 - l := by omega
    simp [varMatrixAction, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      covariance, dates]
  · exact fun hnot => (hnot hk).elim

theorem inner_varForecastError_two (A : Matrix d d ℝ) (innovation : ℕ → d → H)
    (sigma : Matrix d d ℝ)
    (covariance : ∀ s t i j, ⟪innovation s i, innovation t j⟫ = if s = t then sigma i j else 0)
    (i j : d) :
    ⟪varForecastError A innovation 2 i, varForecastError A innovation 2 j⟫ =
      (sigma + A * sigma * Aᵀ) i j := by
  simp [inner_varForecastError _ _ _ covariance, Finset.sum_range_succ]

end Econometrics.Statistics
