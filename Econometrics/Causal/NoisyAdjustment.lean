module

public import Econometrics.Causal.NoisyDesign
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Identification and the influence function with noisy responses

The observed experiment has six possible
records. The path derivative allows all six masses to move, including changes
in stratum frequencies. The benchmark has equal frequencies only at time zero.
-/

@[expose] public section
open MeasureTheory Econometrics.Causal Econometrics.Causal.AdjustmentModel
namespace Econometrics.NoisyAdjustment
noncomputable section

variable {p m : Bool → ℝ} (hp : Valid p) (hm : Valid m)

theorem exchangeable : (model hp hm).MeanExchangeable bit := by
  intro x a _
  cases a <;> simp [stratumMoment, armMass, armMoment, covariateMass, observedLaw,
    potentialLaw, model, bit]
  ring

theorem overlap (h : ∀ x, 0 < p x ∧ p x < 1) : (model hp hm).PositiveOverlap := by
  intro x d _
  have ⟨h₁,h₂⟩ := h x
  cases d <;> simp [armMass, observedLaw, potentialLaw, model] <;> linarith

theorem full_mean : (model hp hm).armMean bit true = target m := by
  simp [armMean, stratumMoment, potentialLaw, model, bit, target]
  ring

theorem adjustment (h : ∀ x, 0 < p x ∧ p x < 1) :
    standardizedMean bit (model hp hm).observedLaw true = target m ∧
    ipwArmMean bit (model hp hm).observedLaw true
      (fun x => armPropensity (model hp hm).observedLaw x true) = target m := by
  rw [← full_mean hp hm]
  exact ⟨((model hp hm).armMean_eq_standardizedMean bit true (exchangeable hp hm)
    (overlap hp hm h)).symm, (model hp hm).ipwArmMean_eq_armMean bit true
    (exchangeable hp hm) (overlap hp hm h)⟩

/-- Conditional expectation given the stratum, with fixed training outputs. -/
theorem cell_bias (p m e r : Bool → ℝ) (x : Bool) (he : e x ≠ 0) :
    cell p m (score e r) x - m x = (r x - m x) * (e x - p x) / e x := by
  simp [cell, score, bit]
  field_simp
  ring

theorem bias_bound (e r : Bool → ℝ) {δ a b : ℝ} (hd : 0 < δ) (he : ∀ x, δ ≤ e x)
    (ha : ∀ x, |r x - m x| ≤ a) (hb : ∀ x, |e x - p x| ≤ b) :
    |(∫ z, score e r z ∂law hp hm) - target m| ≤ a * b / δ := by
  have aux (x : Bool) : |cell p m (score e r) x - m x| ≤ a * b / δ := by
    have hx := hd.trans_le (he x)
    rw [cell_bias _ _ _ _ _ hx.ne', abs_div, abs_mul, abs_of_pos hx]
    exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans (ha x)) ((abs_nonneg _).trans (hb x)))
      (mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))) hd (he x)
  rw [expectation, abs_le]
  unfold target
  constructor <;> linarith [(abs_le.mp (aux true)).1, (abs_le.mp (aux true)).2,
    (abs_le.mp (aux false)).1, (abs_le.mp (aux false)).2]

/-- Contribution of one stratum to the observed standardization functional,
with control outcomes fixed at zero. -/
def contribution (q : Obs → ℝ) (x : Bool) :=
  (q (x,true,true) + q (x,true,false) + q (x,false,false)) *
    (q (x,true,true) / (q (x,true,true) + q (x,true,false)))

/-- Observed standardization formula for arbitrary stratum weights.
The excluded record cannot occur because control outcomes vanish. -/
theorem contribution_eq (q : Obs → ℝ) (hz : ∀ x, q (x,false,true) = 0) :
    contribution q true + contribution q false =
      standardizedMean bit (fun x d y => q (x,d,y)) true := by
  simp [standardizedMean, contribution, covariateMass, armMoment, armMass, bit, hz]

def mass (p m : Bool → ℝ) (z : Obs) :=
  if z.2.1 then p z.1 * (if z.2.2 then m z.1 else 1 - m z.1) / 2
  else if z.2.2 then 0 else (1 - p z.1) / 2

theorem observed_mass (z : Obs) :
    (model hp hm).observedLaw z.1 z.2.1 z.2.2 = mass p m z := by
  rcases z with ⟨x,d,y⟩
  cases d <;> cases y <;> simp [mass, observedLaw, potentialLaw, model]
  ring

private theorem cell_deriv (x : Bool) (h : 0 < p x)
    (q : ℝ → Obs → ℝ) (s : Obs → ℝ) (hq : q 0 = mass p m)
    (hs : ∀ z, HasDerivAt (fun t => q t z) (mass p m z * s z) 0) :
    HasDerivAt (fun t => contribution (q t) x)
      (cell p m (fun z => score p m z * s z) x / 2) 0 := by
  have h₁ := hs (x,true,true)
  have h₂ := hs (x,true,false)
  have h₃ := hs (x,false,false)
  have hd : q 0 (x,true,true) + q 0 (x,true,false) = p x / 2 := by
    rw [hq]; simp [mass]; ring
  have hn : q 0 (x,true,true) + q 0 (x,true,false) ≠ 0 := hd ▸ (by positivity)
  have H := ((h₁.add h₂).add h₃).mul (h₁.div (h₁.add h₂) hn)
  convert H using 1
  · rfl
  simp only [Pi.div_apply, Pi.add_apply, hq, mass, cell, score, bit, Bool.false_eq_true, ↓reduceIte]
  rw [show p x * m x / 2 + p x * (1 - m x) / 2 = p x / 2 by ring]
  field_simp
  ring

/-- Influence identity for every differentiable path on the six-record
support through the baseline, with mean-zero likelihood score. -/
theorem path_derivative (h : ∀ x, 0 < p x)
    (q : ℝ → Obs → ℝ) (s : Obs → ℝ) (hq : q 0 = mass p m)
    (hs : ∀ z, HasDerivAt (fun t => q t z) (mass p m z * s z) 0)
    (hzero : (∫ z, s z ∂law hp hm) = 0) :
    HasDerivAt (fun t => contribution (q t) true + contribution (q t) false)
      (∫ z, influence p m z * s z ∂law hp hm) 0 := by
  have H := (cell_deriv true (h true) q s hq hs).add (cell_deriv false (h false) q s hq hs)
  rw [expectation] at hzero ⊢
  convert H using 1
  unfold target cell influence at *
  linear_combination -target m * hzero

/-- Losing treatment support at X=false conceals a change in the risk there,
even with exchangeability and unchanged covariate and assignment laws. -/
theorem lost_support :
    ∃ A B : AdjustmentModel Bool Bool, A.MeanExchangeable bit ∧ B.MeanExchangeable bit ∧
      A.observedLaw = B.observedLaw ∧ armMass A.observedLaw false true = 0 ∧
      A.armMean bit true ≠ B.armMean bit true := by
  have he : Valid (fun x => if x then (1:ℝ)/2 else 0) := by intro x; cases x <;> norm_num
  have hr : Valid (fun _ => (3:ℝ)/4) := by intro x; norm_num
  refine ⟨model he design_valid, model he hr, exchangeable _ _, exchangeable _ _, ?_, ?_, ?_⟩
  · funext x d y
    cases x <;> cases d <;> cases y <;> norm_num [observedLaw, potentialLaw, model, design]
  · norm_num [armMass, observedLaw, potentialLaw, model]
  · rw [full_mean, full_mean]; norm_num [target, design]

end
end Econometrics.NoisyAdjustment
