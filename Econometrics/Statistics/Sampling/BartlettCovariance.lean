module

public import Econometrics.Statistics.Sampling.Bartlett
public import Econometrics.Statistics.Sampling.ProbabilityLimits
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Bartlett covariance from scalar score projections -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace Econometrics.Statistics

variable {Ω ι : Type*}

/-- The sample-centered Bartlett covariance between the coordinates of a score. -/
noncomputable def bartlettSampleCovariance (score : ι → ℕ → Ω → ℝ) (n B : ℕ)
    (ω : Ω) (i j : ι) : ℝ :=
  bartlettCovariance (fun t k => score k t ω - scoreSampleMean (score k) n ω) n B i j

private theorem scoreSampleMean_linear (f g : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (ω : Ω) :
    scoreSampleMean (fun t ω => f t ω + a * g t ω) n ω =
      scoreSampleMean f n ω + a * scoreSampleMean g n ω := by
  unfold scoreSampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem bartlettWindow_linear (x : ℕ → ι → ℝ) (i j : ι) (a : ℝ) (n B t : ℕ) :
    bartlettWindow (fun k (_ : Unit) => x k i + a * x k j) n B t () =
      bartlettWindow x n B t i + a * bartlettWindow x n B t j := by
  unfold bartlettWindow
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all

private theorem bartlettLRV_linear (score : ι → ℕ → Ω → ℝ)
    (n B : ℕ) (ω : Ω) (i j : ι) (a : ℝ) :
    bartlettLRV (fun t ω => score i t ω + a * score j t ω) n B ω =
      (∑ t ∈ Finset.range (n + B - 1),
        (bartlettWindow (fun k l => score l k ω - scoreSampleMean (score l) n ω) n B t i +
          a * bartlettWindow (fun k l => score l k ω - scoreSampleMean (score l) n ω) n B t j)^2) /
        ((n : ℝ) * B) := by
  let x (k : ℕ) (l : ι) := score l k ω - scoreSampleMean (score l) n ω
  have hCenter : (fun t (_ : Unit) => score i t ω + a * score j t ω -
      scoreSampleMean (fun t ω => score i t ω + a * score j t ω) n ω) =
      fun t (_ : Unit) => x t i + a * x t j := by
    funext t u
    rw [scoreSampleMean_linear]
    dsimp [x]
    ring
  unfold bartlettLRV
  rw [hCenter, bartlettCovariance_eq_window]
  have hw (t : ℕ) := bartlettWindow_linear x i j a n B t
  change (∑ t ∈ Finset.range (n + B - 1),
      bartlettWindow (fun k (_ : Unit) => x k i + a * x k j) n B t () *
        bartlettWindow (fun k (_ : Unit) => x k i + a * x k j) n B t ()) / _ =
        (∑ t ∈ Finset.range (n + B - 1),
          (bartlettWindow x n B t i + a * bartlettWindow x n B t j)^2) / _
  simp only [hw, pow_two]

/-- Each sample-centered covariance entry is one quarter of the difference of
Bartlett variances of the coordinate sum and difference. -/
theorem bartlettSampleCovariance_eq_polarization (score : ι → ℕ → Ω → ℝ) (n B : ℕ)
    (ω : Ω) (i j : ι) :
    bartlettSampleCovariance score n B ω i j =
      (bartlettLRV (fun t ω => score i t ω + score j t ω) n B ω -
        bartlettLRV (fun t ω => score i t ω - score j t ω) n B ω) / 4 := by
  have hp := bartlettLRV_linear score n B ω i j 1
  have hm := bartlettLRV_linear score n B ω i j (-1)
  simp only [one_mul] at hp
  simp only [neg_one_mul, ← sub_eq_add_neg] at hm
  rw [hp, hm, bartlettSampleCovariance, bartlettCovariance_eq_window, ← sub_div,
    ← Finset.sum_sub_distrib]
  let s := Finset.range (n + B - 1)
  let x (k : ℕ) (l : ι) := score l k ω - scoreSampleMean (score l) n ω
  let W := bartlettWindow x n B
  have hq (t : ℕ) : (W t i + W t j)^2 - (W t i - W t j)^2 = 4 * (W t i * W t j) := by
    ring
  change (∑ t ∈ s, W t i * W t j) / _ =
    (∑ t ∈ s, ((W t i + W t j)^2 - (W t i - W t j)^2)) / _ / 4
  simp_rw [hq, ← Finset.mul_sum]
  ring

/-- For either a fixed or varying bandwidth, scalar limits for the coordinate
sum and difference give a probability limit for the covariance entry. -/
theorem tendstoInMeasure_bartlettSampleCovariance_entry [MeasurableSpace Ω] {μ : Measure Ω}
    (score : ι → ℕ → Ω → ℝ) (B : ℕ → ℕ) (i j : ι) {vp vm : ℝ}
    (hp : TendstoInMeasure μ
      (fun n => bartlettLRV (fun t ω => score i t ω + score j t ω) n (B n))
      atTop (fun _ => vp))
    (hm : TendstoInMeasure μ
      (fun n => bartlettLRV (fun t ω => score i t ω - score j t ω) n (B n))
      atTop (fun _ => vm)) :
    TendstoInMeasure μ (fun n ω => bartlettSampleCovariance score n (B n) ω i j) atTop
      (fun _ => (vp - vm) / 4) := by
  have h := tendstoInMeasure_continuousAt_const (tendstoInMeasure_prod_const hp hm)
    (f := fun p : ℝ × ℝ => (p.1 - p.2) / 4) (by fun_prop)
  have he : (fun n ω => bartlettSampleCovariance score n (B n) ω i j) =
      fun n ω => (bartlettLRV (fun t ω => score i t ω + score j t ω) n (B n) ω -
        bartlettLRV (fun t ω => score i t ω - score j t ω) n (B n) ω) / 4 := by
    funext n ω
    exact bartlettSampleCovariance_eq_polarization score n (B n) ω i j
  rw [he]
  exact h

/-- At a fixed window length, the entrywise limit retains the Bartlett weights in
both projected lag profiles. -/
theorem tendstoInMeasure_bartlettSampleCovariance_fixed [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (score : ι → ℕ → Ω → ℝ) (B : ℕ) (i j : ι)
    (γp γm : ℕ → ℝ)
    (hpMem : ∀ᶠ n in atTop, ∀ h < B, MemLp
      (bartlettSampleLag (fun t ω => score i t ω + score j t ω) n h) 2 μ)
    (hmMem : ∀ᶠ n in atTop, ∀ h < B, MemLp
      (bartlettSampleLag (fun t ω => score i t ω - score j t ω) n h) 2 μ)
    (hp : ∀ h < B, Tendsto (fun n => lpNorm (fun ω =>
      bartlettSampleLag (fun t ω => score i t ω + score j t ω) n h ω - γp h) 2 μ) atTop (𝓝 0))
    (hm : ∀ h < B, Tendsto (fun n => lpNorm (fun ω =>
      bartlettSampleLag (fun t ω => score i t ω - score j t ω) n h ω - γm h) 2 μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => bartlettSampleCovariance score n B ω i j) atTop
      (fun _ => (bartlettLagSum γp B - bartlettLagSum γm B) / 4) :=
  tendstoInMeasure_bartlettSampleCovariance_entry score (fun _ => B) i j
    (tendstoInMeasure_bartlettLRV_fixed _ γp B hpMem hp)
    (tendstoInMeasure_bartlettLRV_fixed _ γm B hmMem hm)

/-- With growing windows, entrywise consistency follows from the covariance-tail
and aggregate sample-error bounds for the two scalar projections. -/
theorem tendstoInMeasure_bartlettSampleCovariance_growing
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (score : ι → ℕ → Ω → ℝ) (B : ℕ → ℕ) (i j : ι) (γp γm : ℕ → ℝ)
    (ep em : ℕ → ℝ) (hB : Tendsto B atTop atTop) (hlen : ∀ᶠ n in atTop, B n ≤ n)
    (hγp : Summable (fun h => |γp h|)) (hγm : Summable (fun h => |γm h|))
    (hpMem : ∀ᶠ n in atTop, ∀ h < B n, MemLp
      (bartlettSampleLag (fun t ω => score i t ω + score j t ω) n h) 2 μ)
    (hmMem : ∀ᶠ n in atTop, ∀ h < B n, MemLp
      (bartlettSampleLag (fun t ω => score i t ω - score j t ω) n h) 2 μ)
    (hp : ∀ᶠ n in atTop, ∀ h < B n, lpNorm (fun ω =>
      bartlettSampleLag (fun t ω => score i t ω + score j t ω) n h ω - γp h) 2 μ ≤ ep n)
    (hm : ∀ᶠ n in atTop, ∀ h < B n, lpNorm (fun ω =>
      bartlettSampleLag (fun t ω => score i t ω - score j t ω) n h ω - γm h) 2 μ ≤ em n)
    (hRp : Tendsto (fun n => (2 : ℝ) * B n * ep n) atTop (𝓝 0))
    (hRm : Tendsto (fun n => (2 : ℝ) * B n * em n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => bartlettSampleCovariance score n (B n) ω i j) atTop
      (fun _ => ((∑' h, (if h = 0 then (1 : ℝ) else 2) * γp h) -
        (∑' h, (if h = 0 then (1 : ℝ) else 2) * γm h)) / 4) :=
  tendstoInMeasure_bartlettSampleCovariance_entry score B i j
    (tendstoInMeasure_bartlettLRV_growing _ γp B ep hB hlen hγp hpMem hp hRp)
    (tendstoInMeasure_bartlettLRV_growing _ γm B em hB hlen hγm hmMem hm hRm)

/-- In finitely many coordinates, entrywise probability limits give simultaneous
matrix convergence in the maximum-entry metric. -/
theorem tendstoInMeasure_bartlettSampleCovariance [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (score : ι → ℕ → Ω → ℝ) (B : ℕ → ℕ) (V : ι → ι → ℝ)
    (hV : ∀ i j, TendstoInMeasure μ
      (fun n ω => bartlettSampleCovariance score n (B n) ω i j) atTop (fun _ => V i j)) :
    TendstoInMeasure μ (fun n ω => bartlettSampleCovariance score n (B n) ω) atTop
      (fun _ => V) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hSum : Tendsto
      (fun n => ∑ p : ι × ι, μ {ω | ε ≤ dist (bartlettSampleCovariance score n (B n) ω p.1 p.2)
        (V p.1 p.2)}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (ι × ι))
      (fun p _ => tendstoInMeasure_iff_dist.mp (hV p.1 p.2) ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
  intro n
  have hSub : {ω | ε ≤ dist (bartlettSampleCovariance score n (B n) ω) V} ⊆
      ⋃ p : ι × ι, {ω | ε ≤ dist (bartlettSampleCovariance score n (B n) ω p.1 p.2) (V p.1 p.2)} := by
    intro ω hω
    by_contra hh
    have hDist : dist (bartlettSampleCovariance score n (B n) ω) V < ε := by
      apply (dist_pi_lt_iff hε).2
      intro i
      apply (dist_pi_lt_iff hε).2
      intro j
      exact lt_of_not_ge (fun hij => hh (Set.mem_iUnion.mpr ⟨(i, j), hij⟩))
    exact (not_lt_of_ge hω) hDist
  have hUnion := measure_iUnion_le (μ := μ) fun p : ι × ι =>
    {ω | ε ≤ dist (bartlettSampleCovariance score n (B n) ω p.1 p.2) (V p.1 p.2)}
  exact (measure_mono hSub).trans (by simpa only [tsum_fintype] using hUnion)

end Econometrics.Statistics
