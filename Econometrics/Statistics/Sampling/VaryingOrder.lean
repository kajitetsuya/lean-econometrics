module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Positivity

/-! # Stochastic order for a sequence of experiments

Each row can have its own sample space and law. Tail sets use the real value
of the probability measure, including its outer-measure interpretation.
No coupling or independence across rows is required.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Econometrics.Statistics

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}

/-- Bounded in probability along the given experiments. -/
def BoundedAlong (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (μ n).real {ω | K ≤ ‖X n ω‖} < ε

/-- Negligible in probability along the given experiments. -/
def NegligibleAlong (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0)

theorem negligibleAlong_const_iff {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {T : ℕ → S → E} :
    NegligibleAlong (fun _ => P) T ↔ TendstoInMeasure P T atTop (fun _ => 0) := by
  simp only [NegligibleAlong, tendstoInMeasure_iff_measureReal_norm, sub_zero]

/-- A distributional limit bounds norm tails by Portmanteau on closed sets. -/
theorem boundedAlong_of_tendstoInDistribution
    [MeasurableSpace E] [BorelSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ ν) :
    BoundedAlong μ X := by
  intro ε hε
  let tail (k : ℕ) := {x : E | (k : ℝ) ≤ ‖x‖}
  have hc (k : ℕ) : IsClosed (tail k) := isClosed_le continuous_const continuous_norm
  have hm : Antitone tail := by
    intro i j hij x hx
    change (i : ℝ) ≤ ‖x‖
    exact le_trans (Nat.cast_le.mpr hij) (show (j : ℝ) ≤ ‖x‖ from hx)
  have he : (⋂ k, tail k) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hk.not_ge (Set.mem_iInter.mp hx k)
  have ht := tendsto_measure_iInter_atTop (μ := ν.map Z)
    (fun k => (hc k).measurableSet.nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  obtain ⟨k, hk, htail⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
  refine ⟨k, Nat.cast_pos.mpr hk, ?_⟩
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hc k)
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt htail)] with n hn
  change (μ n).map (X n) (tail k) < ENNReal.ofReal ε at hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hc k).measurableSet] at hn
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn
    |>.trans_le (ENNReal.toReal_ofReal hε.le).le

/-- A diverging deterministic normalization and bounded scaled error imply consistency. -/
theorem negligibleAlong_of_bounded_scaled_error [NormedSpace ℝ E]
    {r : ℕ → ℝ} {x : E} (hr : Tendsto r atTop atTop)
    (h : BoundedAlong μ (fun n ω => r n • (X n ω - x))) :
    NegligibleAlong μ (fun n ω => X n ω - x) := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, ?_⟩
  intro a ha
  obtain ⟨K, _, htail⟩ := h a ha
  filter_upwards [htail, hr.eventually (eventually_ge_atTop (K / ε))] with n hn hrate
  apply lt_of_le_of_lt (measureReal_mono ?_) hn
  intro ω hw
  change K ≤ ‖r n • (X n ω - x)‖
  rw [norm_smul, Real.norm_eq_abs]
  exact (div_le_iff₀ hε).mp (hrate.trans (le_abs_self _)) |>.trans
    (mul_le_mul_of_nonneg_left hw (abs_nonneg _))

/-- Local remainder control outside an exceptional event of vanishing probability.
All three statistics in a row may depend on the same observations. -/
theorem BoundedAlong.local_bound (hX : BoundedAlong μ X) (hY : NegligibleAlong μ Y)
    {R : (n : ℕ) → Ω n → G} (bad : (n : ℕ) → Set (Ω n))
    (hbad : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0))
    (hb : ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ ω, ω ∉ bad n → ‖X n ω‖ < K → ‖Y n ω‖ < δ → ‖R n ω‖ < ε) :
    NegligibleAlong μ R := by
  intro ε he
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, ?_⟩
  intro a ha
  obtain ⟨K,hk,ht⟩ := hX (a/2) (half_pos ha)
  obtain ⟨δ,hd,hl⟩ := hb K hk ε he
  have hsum := hbad.add (hY δ hd)
  rw [add_zero] at hsum
  filter_upwards [ht, hl, hsum.eventually (gt_mem_nhds (half_pos ha))] with n hn h hl'
  refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le {ω | K ≤ ‖X n ω‖} (bad n ∪ {ω | δ ≤ ‖Y n ω‖})).trans_lt ?_)
  · intro ω hw
    by_cases hx : K ≤ ‖X n ω‖
    · exact Or.inl hx
    by_cases hω : ω ∈ bad n
    · exact Or.inr (Or.inl hω)
    exact Or.inr (Or.inr (le_of_not_gt fun hy => (h ω hω (not_le.mp hx) hy).not_ge hw))
  · exact (add_lt_add hn ((measureReal_union_le _ _).trans_lt hl')).trans_eq (add_halves _)

theorem BoundedAlong.bilinear [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (hX : BoundedAlong μ X) (hY : NegligibleAlong μ Y) (B : E →L[ℝ] F →L[ℝ] G) :
    NegligibleAlong μ (fun n ω => B (X n ω) (Y n ω)) := by
  apply hX.local_bound hY (fun _ => ∅) (by simp)
  intro K hK ε hε
  have hC : 0 < (‖B‖ + 1) * K := by positivity
  refine ⟨ε / ((‖B‖ + 1) * K), div_pos hε hC, .of_forall fun n ω _ hx hy => ?_⟩
  exact (B.le_of_opNorm₂_le_of_le (le_add_of_nonneg_right zero_le_one) hx.le le_rfl).trans_lt
    ((lt_div_iff₀' hC).mp hy)

end Econometrics.Statistics
