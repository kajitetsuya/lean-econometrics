module

public import Econometrics.Causal.MeanAdjustmentFinite
public import Econometrics.Causal.DoublyRobust
import Mathlib.Tactic

/-! # A noisy finite adjustment experiment

At baseline X is fair. Conditional on X the
assignment and treated outcome are independent Bernoulli variables. Control
outcomes vanish. The statistical target permits unknown stratum frequencies.
-/

@[expose] public section
open MeasureTheory Econometrics.Causal Econometrics.Causal.AdjustmentModel
namespace Econometrics.NoisyAdjustment
noncomputable section

abbrev Obs := Bool × Bool × Bool
def bit (b : Bool) : ℝ := if b then 1 else 0
def score (p m : Bool → ℝ) (z : Obs) :=
  m z.1 + bit z.2.1 / p z.1 * (bit z.2.2 - m z.1)
def target (m : Bool → ℝ) := (m true + m false)/2
def influence (p m : Bool → ℝ) (z : Obs) := score p m z - target m
def design (x : Bool) : ℝ := if x then 3/4 else 1/4
def Valid (p : Bool → ℝ) := ∀ x, 0 ≤ p x ∧ p x ≤ 1
theorem design_valid : Valid design := by intro x; cases x <;> norm_num [design]

variable {p m : Bool → ℝ} (hp : Valid p) (hm : Valid m)

/-- Joint law in order X, D, Y(0), Y(1). -/
def model : AdjustmentModel Bool Bool where
  mass x d a b := if a then 0 else
    (if d then p x else 1 - p x) * (if b then m x else 1 - m x) / 2
  mass_nonneg x d a b := by
    have ⟨h₀,h₁⟩ := hp x
    have ⟨h₂,h₃⟩ := hm x
    cases a <;> cases d <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact le_rfl | exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  mass_sum := by simp; ring

def law : Measure Obs := MeanAdjustment.Finite.observed (model hp hm)
instance : IsProbabilityMeasure (law hp hm) := by unfold law; infer_instance

def cell (p m : Bool → ℝ) (f : Obs → ℝ) (x : Bool) :=
  p x * (m x * f (x,true,true) + (1 - m x) * f (x,true,false)) +
  (1 - p x) * f (x,false,false)

theorem expectation (f : Obs → ℝ) :
    (∫ z, f z ∂law hp hm) = target (cell p m f) := by
  unfold law
  rw [MeanAdjustment.Finite.integral_observed]
  simp [observedLaw, potentialLaw, model, target, cell]
  ring

theorem centered : (∫ z, influence p m z ∂law hp hm) = 0 := by
  rw [expectation]
  simp [influence, score, target, cell, bit]
  ring

theorem variance_pos (h : ∀ x, 0 < p x) (h' : ∀ x, 0 < m x ∧ m x < 1) :
    0 < ∫ z, influence p m z ^ 2 ∂law hp hm := by
  rw [expectation]
  have pos (x : Bool) : 0 < cell p m (fun z => influence p m z ^ 2) x := by
    have hdiff : influence p m (x,true,true) ≠ influence p m (x,true,false) := by
      simp [influence, score, bit]
      intro he
      have hz : 1 / p x = 0 := by linear_combination he
      exact (one_div_pos.mpr (h x)).ne' hz
    have ht := h x
    have hy := (h' x).1
    have hn := sub_pos.mpr (h' x).2
    unfold cell
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (sub_nonneg.mpr (hp x).2) (sq_nonneg _))
    apply mul_pos ht
    by_cases hz : influence p m (x,true,true) = 0
    · have hne : influence p m (x,true,false) ≠ 0 := fun he => hdiff (hz.trans he.symm)
      positivity
    · positivity
  exact div_pos (add_pos (pos true) (pos false)) (by norm_num)

end
end Econometrics.NoisyAdjustment
