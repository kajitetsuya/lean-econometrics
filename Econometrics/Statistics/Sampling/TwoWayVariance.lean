module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring

/-! # Crossed clusters

A scalar score can be a projection of a vector score. Labels can repeat and
cells need not form a balanced panel. All statements use ordered pairs.
-/

@[expose] public section

namespace Econometrics.Statistics.TwoWay

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {I A B Ω : Type*} [Fintype I] [DecidableEq A] [DecidableEq B]

/-- Sum all entries with a common cluster label, including the diagonal.
Local scalar version of the pair sums. -/
def within (a : I → A) (C : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, if a i = a j then C i j else 0

/-- Cameron, Gelbach and Miller (2011), §2, two-way inclusion-exclusion,
at the score level. The intersection uses joint labels, including repeated cells. -/
def crossed (a : I → A) (b : I → B) (C : I → I → ℝ) : ℝ :=
  within a C + within b C - within (fun i => (a i,b i)) C

/-- Algebraic inclusion-exclusion assuming disjoint pairs contribute zero.
-/
theorem crossed_eq_sum (a : I → A) (b : I → B) (C : I → I → ℝ)
    (h : ∀ i j, a i ≠ a j → b i ≠ b j → C i j = 0) :
    crossed a b C = ∑ i, ∑ j, C i j := by
  unfold crossed within
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : a i = a j
  · by_cases hb : b i = b j <;> simp [ha,hb]
  · by_cases hb : b i = b j
    · simp [ha,hb]
    · simp [ha,hb,h i j ha hb]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Covariance decomposition before any proposed cluster limit theorem.
The off-neighborhood condition is zero covariance. Local derivation. -/
theorem variance_crossed (a : I → A) (b : I → B) (X : I → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (ho : ∀ i j, a i ≠ a j → b i ≠ b j → cov[X i,X j; μ] = 0) :
    Var[fun ω => ∑ i, X i ω; μ] = crossed a b (fun i j => cov[X i,X j; μ]) := by
  rw [crossed_eq_sum a b _ ho]
  exact variance_fun_sum hX

private theorem integral_within (a : I → A) (X : I → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) :
    Integrable (fun ω => within a (fun i j => X i ω * X j ω)) μ ∧
    (∫ ω, within a (fun i j => X i ω * X j ω) ∂μ) =
      within a (fun i j => ∫ ω, X i ω * X j ω ∂μ) := by
  have h (i j : I) : Integrable (fun ω => if a i = a j then X i ω * X j ω else 0) μ := by
    by_cases he : a i = a j
    · simp only [ite_eq_left he]
      exact (hX i).integrable_mul (hX j)
    · simp [he]
  unfold within
  have hi (i : I) := integrable_finsetSum (s := Finset.univ) (fun j _ => h i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : a i = a j <;> simp [he]

/-- For centered observable scores the crossed sum of products is unbiased.
No assertion about fitted residuals or positive semidefiniteness is made.
Local consequence of the two-way score decomposition. -/
theorem unbiased (a : I → A) (b : I → B) (X : I → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, μ[X i] = 0)
    (ho : ∀ i j, a i ≠ a j → b i ≠ b j → cov[X i,X j; μ] = 0) :
    (∫ ω, crossed a b (fun i j => X i ω * X j ω) ∂μ) =
      Var[fun ω => ∑ i, X i ω; μ] := by
  have he (i j : I) : cov[X i,X j; μ] = ∫ ω, X i ω * X j ω ∂μ := by
    rw [covariance_eq_sub (hX i) (hX j), hz, zero_mul, sub_zero]
    rfl
  rw [variance_crossed a b X hX ho]
  simp only [he]
  have ha := integral_within a X hX
  have hb := integral_within b X hX
  have hc := integral_within (fun i => (a i,b i)) X hX
  unfold crossed
  have hd : Integrable (fun ω => within a (fun i j => X i ω * X j ω) +
      within b (fun i j => X i ω * X j ω)) μ := ha.1.add hb.1
  rw [integral_sub hd hc.1, integral_add ha.1 hb.1, ha.2, hb.2, hc.2]

end Econometrics.Statistics.TwoWay
