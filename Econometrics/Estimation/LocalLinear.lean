module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local linear estimation on a fixed design

The abscissae are offsets from the
evaluation point. They may all have the same sign. The weight vector can
encode a kernel and a bandwidth, with zero weights outside its support.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Econometrics.Estimation.LocalLinear

variable {I : Type*} [Fintype I]

def first (w x : I → ℝ) := ∑ i, w i * x i
def second (w x : I → ℝ) := ∑ i, w i * x i ^ 2
def determinant (w x : I → ℝ) := (∑ i, w i) * second w x - first w x ^ 2

/-- Equivalent weights from the two-by-two normal equations. -/
def weight (w x : I → ℝ) (i : I) :=
  (second w x * w i - first w x * (w i * x i)) / determinant w x

def intercept (w x y : I → ℝ) := ∑ i, weight w x i * y i

variable (w x : I → ℝ)

/--. The first coordinate of any solution of the two weighted normal
equations is the equivalent-weight intercept. -/
theorem intercept_of_normal (hd : determinant w x ≠ 0) (y : I → ℝ) (b a : ℝ)
    (h₀ : (∑ i, w i * y i) = (∑ i, w i) * b + first w x * a)
    (h₁ : (∑ i, w i * x i * y i) = first w x * b + second w x * a) :
    intercept w x y = b := by
  have he (i : I) : weight w x i * y i =
      (second w x * (w i * y i) - first w x * (w i * x i * y i)) / determinant w x := by
    unfold weight
    ring
  unfold intercept
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    h₀, h₁, div_eq_iff hd]
  unfold determinant
  ring

/-- Exact reproduction of affine responses, including on a one-sided design.
Local calculation. -/
theorem affine (hd : determinant w x ≠ 0) (b a : ℝ) :
    intercept w x (fun i => b + a*x i) = b := by
  apply intercept_of_normal w x hd _ b a
  · unfold first
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · unfold first second
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/--. A quadratic remainder gives an absolute bias bound for the
intercept applied to the vector of conditional means. -/
theorem bias_le (hd : determinant w x ≠ 0) (m : I → ℝ) (b a C : ℝ)
    (hr : ∀ i, |m i - (b + a*x i)| ≤ C * x i ^ 2) :
    |intercept w x m - b| ≤ C * ∑ i, |weight w x i| * x i ^ 2 := by
  conv_lhs => rhs; rhs; rw [← affine w x hd b a]
  unfold intercept
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/--. Deterministic weights permit integration term by term. -/
theorem expectation (Y : I → Ω → ℝ) (hi : ∀ i, Integrable (Y i) μ) :
    (∫ ω, intercept w x (fun i => Y i ω) ∂μ) =
      intercept w x (fun i => ∫ ω, Y i ω ∂μ) := by
  unfold intercept
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
  simp_rw [integral_const_mul]

/--. Fixed-design variance allowing unequal conditional variances
and requiring only pairwise independence. -/
theorem variance_intercept (Y : I → Ω → ℝ) (hi : ∀ i, MemLp (Y i) 2 μ)
    (hind : ∀ i j, i ≠ j → IndepFun (Y i) (Y j) μ) :
    Var[fun ω => intercept w x (fun i => Y i ω); μ] =
      ∑ i, weight w x i ^ 2 * Var[Y i; μ] := by
  let Z := fun i => fun ω => weight w x i * Y i ω
  have he : (fun ω => intercept w x (fun i => Y i ω)) = ∑ i, Z i := by
    ext ω
    simp [intercept,Z]
  have hp (i : I) : MemLp (Z i) 2 μ := (hi i).const_smul (weight w x i)
  have hz (i j : I) (hne : i ≠ j) : IndepFun (Z i) (Z j) μ :=
    (hind i j hne).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [he, IndepFun.variance_sum (fun i _ => hp i) (fun i _ j _ => hz i j)]
  exact Finset.sum_congr rfl fun i _ => variance_const_mul _ _ _

end Econometrics.Estimation.LocalLinear
end
