module

public import Econometrics.Statistics.Sampling.MovingAverage
public import Econometrics.Statistics.Sampling.StochasticOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Terminal limits for a finite moving average

For a finite lag set L, let q be its maximum (zero for the empty set).
Observation i uses innovations at times i + (q − j), j ∈ L. Indexing from q
retains the needed prehistory without requiring negative time indices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology ENNReal
noncomputable section
namespace Econometrics.Statistics.FiniteFilterMean

variable {Ω : Type*} (θ : ℝ) (L : Finset ℕ) (w : ℕ → ℝ) (ε : ℕ → Ω → ℝ)

def process (i : ℕ) (ω : Ω) : ℝ :=
  θ + ∑ j ∈ L, w j * ε (i + (L.sup id - j)) ω

/-- A weighted sum of the innovations in a finite boundary window. -/
def boundary (i : ℕ) : Ω → ℝ :=
  ∑ j ∈ L, (-w j) • ∑ k ∈ Finset.range (L.sup id - j), ε (i+k)

/-- At any centering value m the difference from an unshifted weighted
innovation is a first difference of the boundary process. -/
theorem decomposition (m : ℝ) (i : ℕ) (ω : Ω) :
    process θ L w ε i ω - (θ + (∑ j ∈ L, w j) * m) =
      (∑ j ∈ L, w j) * (ε i ω - m) + boundary L w ε i ω - boundary L w ε (i+1) ω := by
  have hd (r : ℕ) : (∑ k ∈ Finset.range r, ε (i+1+k) ω) -
      (∑ k ∈ Finset.range r, ε (i+k) ω) = ε (i+r) ω - ε i ω := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show i+1+r = i+r.succ by omega]
      linarith
  simp only [process, boundary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_sub_add_left_eq_sub, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := hd (L.sup id - j)
  rw [show ε (i+(L.sup id-j)) ω = _ from (sub_eq_iff_eq_add.mp he.symm)]
  ring

private theorem normalized (m : ℝ) (n : ℕ) (ω : Ω) :
    Real.sqrt n * (scoreSampleMean (process θ L w ε) n ω - (θ + (∑ j ∈ L, w j) * m)) =
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        ((∑ j ∈ L, w j) * (ε i ω - m) + boundary L w ε i ω - boundary L w ε (i+1) ω) := by
  simp_rw [← decomposition θ L w ε m]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr := Real.sqrt_pos.mpr hp
  rw [scoreSampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hp.le]

variable [MeasurableSpace Ω] {μ : Measure Ω} {ε}

theorem boundary_memLp (hid : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (h₂ : MemLp (ε 0) 2 μ) (n : ℕ) : MemLp (boundary L w ε n) 2 μ := by
  apply memLp_finsetSum'
  intro j _
  exact (memLp_finsetSum' _ (fun k _ => (hid (n+k)).memLp_iff.mpr h₂)).const_smul _

/-- A fixed finite number of translates has a uniform L² bound. -/
theorem boundary_negligible (hid : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (h₂ : MemLp (ε 0) 2 μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      (boundary L w ε 0 ω - boundary L w ε n ω)) atTop (fun _ => 0) := by
  let C := ∑ j ∈ L, ‖-w j‖ₑ * ∑ _k ∈ Finset.range (L.sup id - j), eLpNorm (ε 0) 2 μ
  have hc : C ≠ ∞ := by
    exact (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.mul_lt_top (eNorm_lt_top)
      (ENNReal.sum_lt_top.mpr fun _ _ => h₂.eLpNorm_ne_top.lt_top)).ne
  apply tendstoInMeasure_coboundary_of_uniform_eLpNorm (boundary L w ε) C hc
  intro n
  unfold boundary
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [eLpNorm_const_smul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun k _ => ((hid (n+k)).eLpNorm_eq 2).le)

variable [IsProbabilityMeasure μ]

/-- The coefficient sum multiplies the innovation limit. The mean of the
innovations and the intercept are both allowed to be nonzero. -/
theorem mean_clt (hi : iIndepFun ε μ) (hid : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (h₂ : MemLp (ε 0) 2 μ) {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[ε 0; μ].toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (scoreSampleMean (process θ L w ε) n ω - (θ + (∑ j ∈ L, w j) * μ[ε 0])))
      atTop (fun z => (∑ j ∈ L, w j) * Z z) (fun _ => μ) ν := by
  let c := ∑ j ∈ L, w j
  let D (i : ℕ) (ω : Ω) := c * (ε i ω - μ[ε 0])
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ h₂ hi hid
  have hd : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, D i ω)
      atTop (fun z => c * Z z) (fun _ => μ) ν := by
    simpa only [D, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_left_comm (Real.sqrt _)⁻¹ c,
      Function.comp_def] using hclt.continuous_comp
        (show Continuous (fun t : ℝ => c*t) from continuous_const.mul continuous_id)
  have hm (n : ℕ) := (boundary_memLp L w hid h₂ n).aemeasurable
  simp_rw [normalized]
  exact tendstoInDistribution_coboundary D (boundary L w ε) _ hd
    (boundary_negligible L w hid h₂) (fun n => ((hm 0).sub (hm n)).const_mul _)

theorem mean_lln (hi : iIndepFun ε μ) (hid : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (h₂ : MemLp (ε 0) 2 μ) :
    TendstoInMeasure μ (scoreSampleMean (process θ L w ε)) atTop
      (fun _ => θ + (∑ j ∈ L, w j) * μ[ε 0]) :=
  tendstoInMeasure_of_bounded_scaled_error (r := fun n => Real.sqrt n)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (boundedAlong_of_tendstoInDistribution (mean_clt θ L w hi hid h₂
      (HasLaw.id (μ := gaussianReal 0 Var[ε 0; μ].toNNReal))))

omit [IsProbabilityMeasure μ] in
/-- With cancellation only the boundary remains, giving convergence in
probability to zero even after multiplying the centered mean by √n. -/
theorem cancellation (hid : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (h₂ : MemLp (ε 0) 2 μ) (hc : (∑ j ∈ L, w j) = 0) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      (scoreSampleMean (process θ L w ε) n ω - θ)) atTop (fun _ => 0) := by
  have he (n : ℕ) (ω : Ω) :
      Real.sqrt n * (scoreSampleMean (process θ L w ε) n ω - θ) =
        (Real.sqrt n)⁻¹ * (boundary L w ε 0 ω - boundary L w ε n ω) := by
    simpa only [hc, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero] using
      (normalized θ L w ε 0 n ω).trans
        (normalized_sum_coboundary (fun i ω => (∑ j ∈ L, w j) * (ε i ω - 0))
          (boundary L w ε) n ω)
  simp_rw [he]
  exact boundary_negligible L w hid h₂

end Econometrics.Statistics.FiniteFilterMean
