module

public import Econometrics.Statistics.Testing.AsymptoticCoverage
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! # Calibration with an estimated quantile

Local derivation of the step following Theorem 4 of Hansen, Lunde and Nason (2011),
p. 467. Conditional CDF consistency is an input. No resampling scheme is asserted
to satisfy it.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Econometrics.Statistics.MCS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : ℕ → Ω → ℝ → ℝ} {F : ℝ → ℝ} {q : ℕ → Ω → ℝ} {p c : ℝ}

/-- Local sufficient conditions for quantile consistency in the discussion on p. 467
of Hansen, Lunde and Nason (2011). The generalized inverse relation permits atoms
in each conditional distribution. Only fixed points off the crossing are needed. -/
theorem bootstrapQuantile_consistent
    (hG : ∀ x, x ≠ c → TendstoInMeasure μ (fun n ω => G n ω x) atTop (fun _ => F x))
    (hq : ∀ n, ∀ᵐ ω ∂μ, ∀ x, q n ω ≤ x ↔ p ≤ G n ω x)
    (hl : ∀ x < c, F x < p) (hr : ∀ x > c, p < F x) :
    TendstoInMeasure μ q atTop (fun _ => c) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  let a := c - ε
  let b := c + ε / 2
  have ha : a < c := sub_lt_self _ hε
  have hb : c < b := lt_add_of_pos_right _ (half_pos hε)
  have h₁ := tendstoInMeasure_iff_dist.mp (hG a ha.ne) _ (sub_pos.mpr (hl a ha))
  have h₂ := tendstoInMeasure_iff_dist.mp (hG b hb.ne') _ (sub_pos.mpr (hr b hb))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h₁.add h₂) (fun _ => bot_le) fun n => ?_
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hq n] with ω hw hd
  change ε ≤ dist (q n ω) c at hd
  rw [Real.dist_eq, le_abs] at hd
  rcases hd with h | h
  · right
    have hs := mt (hw b).mpr (show ¬ q n ω ≤ b by unfold b; linarith)
    change F b - p ≤ dist (G n ω b) (F b)
    rw [Real.dist_eq, le_abs]
    exact Or.inr (by linarith)
  · left
    have hs := (hw a).mp (by unfold a; linarith)
    change p - F a ≤ dist (G n ω a) (F a)
    rw [Real.dist_eq, le_abs]
    exact Or.inl (by linarith)

/-- Local random-cutoff size result for Hansen, Lunde and Nason (2011), p. 467.
The crossing is continuous (zero mass at the critical value). No independence
between the statistic and its conditional quantile is required. -/
theorem tendsto_bootstrapReject [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : TendstoInDistribution T atTop id (fun _ => μ) ν)
    (hG : ∀ x, x ≠ c → TendstoInMeasure μ (fun n ω => G n ω x) atTop
      (fun _ => ν.real (Set.Iic x)))
    (hq : ∀ n, ∀ᵐ ω ∂μ, ∀ x, q n ω ≤ x ↔ p ≤ G n ω x)
    (hm : ∀ n, AEMeasurable (q n) μ)
    (hl : ∀ x < c, ν.real (Set.Iic x) < p) (hr : ∀ x > c, p < ν.real (Set.Iic x))
    (hc : ν.real (Set.Iic c) = p) (hzero : ν {c} = 0) :
    Tendsto (fun n => μ.real {ω | q n ω < T n ω}) atTop (𝓝 (1 - p)) := by
  have hcons := bootstrapQuantile_consistent (F := fun x => ν.real (Set.Iic x)) hG hq hl hr
  have h := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (show Continuous (fun z : ℝ × ℝ => z.1 - z.2) from continuous_fst.sub continuous_snd) hcons hm
  have hb : (ν.map (fun z => z - c)) (frontier (Set.Ioi 0)) = 0 := by
    rw [frontier_Ioi, Measure.map_apply
      (show Measurable (fun z : ℝ => z - c) from measurable_id.sub measurable_const)
      (measurableSet_singleton _)]
    exact measure_mono_null (fun z hz => sub_eq_zero.mp hz) hzero
  have ht := tendsto_measureReal_acceptance h measurableSet_Ioi hb
  have he : ν.real (Set.Ioi c) = 1 - p := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, hc]
  rw [← he]
  simpa [Set.Ioi, sub_pos, Function.comp] using ht

end Econometrics.Statistics.MCS
