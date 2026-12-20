module

public import Econometrics.Inference.PartialIdentification.Experiments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics
noncomputable section

namespace IMRow

variable {P : Type*} {D : ℕ → P → IMRow} {r : ℕ → ℝ} {w : P → ℝ}

private theorem window (hr : Tendsto r atTop atTop) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun n => r n * a n) atTop atTop := by
  have ht := Real.tendsto_sqrt_atTop.comp hr
  refine ⟨fun n => (Real.sqrt (max 1 (r n)))⁻¹,
    fun n => inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))),
    ht.inv_tendsto_atTop.congr' ?_, ht.congr' ?_⟩
  · filter_upwards [hr.eventually (eventually_ge_atTop 1)] with n hn
    simp [max_eq_right hn]
  · filter_upwards [hr.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < r n := zero_lt_one.trans_le hn
    simp only [Function.comp_apply, max_eq_right hn, ← div_eq_mul_inv]
    rw [eq_div_iff (Real.sqrt_pos.mpr hp).ne', Real.mul_self_sqrt hp.le]

/-- A projection condition sufficient for Stoye's ordering lemma. The two tails
at every positive distance approach the same reference uniformly in the law.
A centered Gaussian width approximation may have zero variance. -/
def SymmetricWidth (D : ℕ → P → IMRow) (r : ℕ → ℝ) (w : P → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ tail : P → ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ p,
    |(D n p).μ.real {ω | (D n p).error (r n) (w p) ω < -ε} - tail p| < δ ∧
    |(D n p).μ.real {ω | ε < (D n p).error (r n) (w p) ω} - tail p| < δ

/-- Stoye's Lemma 3 via a fixed earlier row. Once the uniform approximation is
accurate there, ordering forces the negative tail to vanish at that row for
all sufficiently narrow laws. The same reference controls both later tails. -/
theorem localWidth_of_ordered (hr : Tendsto r atTop atTop)
    (hg : SymmetricWidth D r w)
    (ho : ∀ n p, ∀ᵐ ω ∂(D n p).μ, (D n p).l ω ≤ (D n p).u ω) :
    LocalWidth D r w := by
  obtain ⟨a,ha,hz,hd⟩ := window hr
  refine ⟨a,ha,hz,hd,?_⟩
  intro ε δ hε hδ
  obtain ⟨tail,ht⟩ := hg ε hε
  have hh := ht (δ/4) (by positivity)
  obtain ⟨k,hk,hpos⟩ := (hh.and (hr.eventually (eventually_gt_atTop 0))).exists
  filter_upwards [hh, hz.eventually (gt_mem_nhds (div_pos hε hpos))] with n hn hn'
  intro p hp
  have hs : w p * r k < ε := (lt_div_iff₀ hpos).mp (hp.trans_lt hn')
  have he : (D k p).μ {ω | (D k p).error (r k) (w p) ω < -ε} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ho k p] with ω hω
    change ¬ r k * ((D k p).u ω - (D k p).l ω - w p) < -ε
    linarith [mul_nonneg hpos.le (sub_nonneg.mpr hω)]
  have hb := (hk p).1
  rw [measureReal_def, he, ENNReal.toReal_zero] at hb
  have h1 := (hn p).1
  have h2 := (hn p).2
  have hs' := measureReal_union_le (μ := (D n p).μ)
    {ω | (D n p).error (r n) (w p) ω < -ε} {ω | ε < (D n p).error (r n) (w p) ω}
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans hs') ?_
  · intro ω hω
    change ε < |(D n p).error (r n) (w p) ω| at hω
    change (D n p).error (r n) (w p) ω < -ε ∨ ε < (D n p).error (r n) (w p) ω
    by_contra! hbad
    exact (not_le.mpr hω) (abs_le.mpr hbad)
  · linarith [(abs_lt.mp hb).1, (abs_lt.mp h1).2, (abs_lt.mp h2).2]

/-- Imbens–Manski's power envelope, with the exponent and constant allowed
to depend on the requested tail probability. -/
theorem localWidth_of_power (hr : Tendsto r atTop atTop) (hw : ∀ p, 0 ≤ w p)
    (h : ∀ δ : ℝ, 0 < δ → ∃ v K : ℝ, 0 < v ∧ 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ p,
      (D n p).μ.real {ω | K * w p ^ v < |(D n p).error (r n) (w p) ω|} < δ) :
    LocalWidth D r w := by
  obtain ⟨a,ha,hz,hd⟩ := window hr
  refine ⟨a,ha,hz,hd,?_⟩
  intro ε δ hε hδ
  obtain ⟨v,K,hv,hK,hp⟩ := h δ hδ
  have ht := ((Real.continuousAt_rpow_const 0 v (.inr hv.le)).tendsto.comp hz).const_mul K
  simp only [Function.comp_apply, Real.zero_rpow hv.ne', mul_zero] at ht
  filter_upwards [hp,ht.eventually (gt_mem_nhds hε)] with n hn hsmall
  intro p hle
  refine lt_of_le_of_lt (measureReal_mono ?_) (hn p)
  exact fun ω hω => lt_trans (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hw p) hle hv.le) hK) hsmall) hω

end IMRow
end
end Econometrics.Statistics

