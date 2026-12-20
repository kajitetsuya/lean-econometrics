module

public import Econometrics.Inference.BinaryReceipt
import Mathlib.Tactic

/-! # Ratio intervals with binary take-up

The regular interval uses the known
variance of the paired error. At zero observed take-up it reports the whole
line. The probability cost of this convention is bounded uniformly.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace Econometrics.Inference.BinaryReceipt
noncomputable section

def received (n : ℕ) (x : ℕ → Pair) := ∑ i ∈ Finset.range n, bit (x i).1

def ratioSet (n : ℕ) (x : ℕ → Pair) (c : ℝ) : Set ℝ :=
  let d := received n x
  let y := ∑ i ∈ Finset.range n, (x i).2
  if 0 < d then Icc (y/d - c*Real.sqrt n/d) (y/d + c*Real.sqrt n/d) else univ

/-- Conditional on at least one receipt, the usual ratio interval is
exactly the inverted residual test as a set, without a delta approximation. -/
theorem ratio_iff (n : ℕ) (hn : 0 < n) (x : ℕ → Pair) (hd : 0 < received n x)
    (b c : ℝ) : b ∈ ratioSet n x c ↔ pivot b n x ∈ Icc (-c) c := by
  have hs : 0 < Real.sqrt n := by positivity
  simp only [ratioSet, ite_eq_left hd, mem_Icc, pivot, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sub_div, ← add_div, div_le_iff₀ hd, le_div_iff₀ hd,
    div_le_iff₀ hs, le_div_iff₀ hs]
  unfold received at *
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (p : Rate) (Z : ℕ → Ω → Pair) (hi : iIndepFun Z μ) (hl : ∀ i, HasLaw (Z i) (law p) μ)

include hi hl in
omit [IsProbabilityMeasure μ] in
theorem no_receipt (n : ℕ) :
    μ.real (⋂ i ∈ Finset.range n, {ω | (Z i ω).1 = false}) = (1 - (p : ℝ)) ^ n := by
  let B : Set Pair := Prod.fst ⁻¹' {false}
  have hb : MeasurableSet B := measurable_fst (measurableSet_singleton false)
  have hi' : μ (⋂ i ∈ Finset.range n, {ω | (Z i ω).1 = false}) =
      ∏ i ∈ Finset.range n, μ {ω | (Z i ω).1 = false} :=
    hi.meas_biInter (fun _ _ => ⟨B,hb,rfl⟩)
  have he (i : ℕ) : μ.real {ω | (Z i ω).1 = false} = 1 - (p : ℝ) := by
    change (μ (Z i ⁻¹' B)).toReal = _
    rw [← Measure.map_apply_of_aemeasurable (hl i).aemeasurable hb, (hl i).map_eq]
    change ((law p) (Prod.fst ⁻¹' {false})).toReal = _
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton false)]
    simp [law, Measure.map_fst_prod]
  rw [measureReal_def, hi', ENNReal.toReal_prod]
  simp only [← measureReal_def, he, Finset.prod_const, Finset.card_range]

include hi hl in
/-- Finite-sample coverage error is at most (1-p)^n. In particular it
vanishes uniformly for any positive lower bound on take-up. -/
theorem regular_bound (θ c : ℝ) (n : ℕ) (hn : 0 < n) :
    let C := {ω | θ ∈ ratioSet n (fun i => observe θ (Z i ω)) c}
    let g := (gaussianReal 0 1).real (Icc (-c) c)
    g ≤ μ.real C ∧ μ.real C ≤ g + (1 - (p : ℝ)) ^ n := by
  intro C g
  let A := {ω | pivot θ n (fun i => observe θ (Z i ω)) ∈ Icc (-c) c}
  let B := ⋂ i ∈ Finset.range n, {ω | (Z i ω).1 = false}
  have ha : μ.real A = g := by
    have h := pivot_law p Z hi hl θ n hn
    unfold g
    rw [measureReal_def, measureReal_def, ← h.map_eq,
      Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Icc]
    rfl
  have hb : μ.real B = (1 - (p : ℝ)) ^ n := no_receipt p Z hi hl n
  rw [← ha, ← hb]
  constructor
  · refine measureReal_mono ?_
    intro ω hw
    by_cases hd : 0 < received n (fun i => observe θ (Z i ω))
    · exact (ratio_iff n hn _ hd θ c).mpr hw
    · simp [C, ratioSet, hd]
  · refine le_trans (measureReal_mono (s₂ := A ∪ B) ?_) (measureReal_union_le _ _)
    intro ω hw
    by_cases hd : 0 < received n (fun i => observe θ (Z i ω))
    · exact Or.inl ((ratio_iff n hn _ hd θ c).mp hw)
    right
    refine mem_iInter₂.mpr fun i hi' => ?_
    change (Z i ω).1 = false
    cases h : (Z i ω).1 with
    | false => rfl
    | true =>
      exfalso
      apply hd
      unfold received
      apply Finset.sum_pos' _ ⟨i,hi',?_⟩
      · intro j _
        simp [observe, bit]
        split <;> norm_num
      · simp [observe, bit, h]

end
end Econometrics.Inference.BinaryReceipt
