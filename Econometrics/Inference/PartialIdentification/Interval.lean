module

public import Econometrics.Inference.PartialIdentification.Calibration
import Mathlib.Tactic.FieldSimp

/-! # The Imbens–Manski interval with a signed sample width -/

@[expose] public section
open MeasureTheory Set

namespace Econometrics.Statistics

/-- The inputs s and t estimate standard deviations on the r scale.
Use the entire line when studentization is undefined. -/
noncomputable def imInterval (l u s t r α : ℝ) : Set ℝ :=
  if 0 < s ∧ 0 < t ∧ 0 < r then
    let c := imCutoff α (r * (u-l) / max s t)
    Icc (l - c*s/r) (u + c*t/r)
  else univ

theorem measurableSet_mem_imInterval {Ω : Type*} [MeasurableSpace Ω]
    {l u s t : Ω → ℝ} (hl : Measurable l) (hu : Measurable u)
    (hs : Measurable s) (ht : Measurable t) (r α θ : ℝ) :
    MeasurableSet {ω | θ ∈ imInterval (l ω) (u ω) (s ω) (t ω) r α} := by
  have hc := (continuous_imCutoff α).measurable.comp
    ((measurable_const.mul (hu.sub hl) : Measurable (fun ω => r * (u ω - l ω))).div (hs.max ht))
  have hg : MeasurableSet {ω | 0 < s ω ∧ 0 < t ω ∧ 0 < r} :=
    (measurableSet_lt measurable_const hs).inter
      ((measurableSet_lt measurable_const ht).inter (MeasurableSet.const _))
  have hi := (measurableSet_le (hl.sub ((hc.mul hs).div_const r))
    (measurable_const (a := θ))).inter
    (measurableSet_le (measurable_const (a := θ)) (hu.add ((hc.mul ht).div_const r)))
  convert hg.ite hi MeasurableSet.univ using 1
  ext ω
  by_cases h : 0 < s ω ∧ 0 < t ω ∧ 0 < r <;>
    simp [imInterval, Set.ite, h, Function.comp_def]
  exact fun a b c => (h ⟨a,b,c⟩).elim

/-- Exact identity including the convention on invalid inputs. -/
theorem imInterval_diagonal {α : ℝ} (ha : 0 < α ∧ α < 1) (x v r : ℝ) :
    imInterval x x (Real.sqrt v) (Real.sqrt v) r α = normalContrastInterval x v r α := by
  simp [imInterval, normalContrastInterval, Real.sqrt_pos, imCutoff_zero ha]

/-- Express membership as two one-sided comparisons on the estimation-error scale. -/
theorem mem_imInterval_iff {l u s t r α θ L U : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    θ ∈ imInterval l u s t r α ↔
      let c := imCutoff α (r * (u-l) / max s t)
      r * (l-L) ≤ c*s + r*(θ-L) ∧ r * (U-u) ≤ c*t + r*(U-θ) := by
  simp only [imInterval, ite_eq_left (show 0 < s ∧ 0 < t ∧ 0 < r from ⟨hs,ht,hr⟩), mem_Icc]
  rw [sub_le_comm, le_div_iff₀ hr, ← sub_le_iff_le_add', le_div_iff₀ hr]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end Econometrics.Statistics
