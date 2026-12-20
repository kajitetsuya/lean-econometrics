module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith


/-!
# Local posterior shape from unnormalized approximations

Reduction motivated by the normalization step of
Kleijn and van der Vaart (2012), Theorem 2.1 (p. 358). The reference law G can depend
on the sample. The hypotheses isolate the local density approximation
and concentration steps, which applications must justify separately.
Mathlib uses the full variation norm with range [0,2] for probabilities.
-/

@[expose] public section

open Filter MeasureTheory Set Econometrics.Statistics
open scoped Topology

namespace Econometrics.Inference

variable {E : Type*} [MeasurableSpace E] {ρ P G : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure G]

/-- Local density comparison on a measurable region B. The posterior density
f has arbitrary positive evidence Z. The reference density g is normalized.
The deterministic inequality cancels Z by cross-multiplication within B.
See Kleijn and van der Vaart (2012), Theorem 2.1 (p. 358). -/
theorem tvDist_le_local_density {B : Set E} (hm : MeasurableSet B)
    {f g : E → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    {Z : ℝ} (hz : 0 < Z)
    (hp : ∀ s : Set E, MeasurableSet s → P.real s = (∫ x in s, f x ∂ρ) / Z)
    (hq : ∀ s : Set E, MeasurableSet s → G.real s = ∫ x in s, g x ∂ρ) :
    tvDist P G ≤ 4 * (∫ x in B, |f x - g x| ∂ρ) + 2 * (P.real Bᶜ + G.real Bᶜ) := by
  let e := ∫ x in B, |f x - g x| ∂ρ
  have he : 0 ≤ e := integral_nonneg (fun _ => abs_nonneg _)
  have err (s : Set E) (hs : MeasurableSet s) (hsub : s ⊆ B) :
      |P.real s * Z - G.real s| ≤ e := by
    rw [(eq_div_iff hz.ne').mp (hp s hs), hq s hs,
      ← integral_sub hf.integrableOn hg.integrableOn]
    have hd := norm_integral_le_integral_norm (μ := ρ.restrict s) (fun x => f x-g x)
    simp only [Real.norm_eq_abs] at hd
    exact hd.trans (setIntegral_mono_set (hf.sub hg).abs.integrableOn
      (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun _ h => hsub h))
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition P G
  let C := s ∩ B
  have hC := hs.measurableSet.inter hm
  have h₁ := (abs_le.mp (err C hC inter_subset_right)).1
  have h₂ := (abs_le.mp (err B hm (Subset.refl B))).2
  have h₃ : P.real B * G.real C - P.real C * G.real B ≤ 2 * e := by
    have h₄ := mul_le_mul_of_nonneg_left h₁ (measureReal_nonneg (μ := P) (s := B))
    have h₅ := mul_le_mul_of_nonneg_left h₂ (measureReal_nonneg (μ := P) (s := C))
    have h₆ := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := P) (s := B)) he
    have h₇ := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := P) (s := C)) he
    linarith
  have htail : G.real s ≤ G.real C + G.real Bᶜ := by
    rw [← measureReal_inter_add_sdiff (μ := G) (s := s) hm]
    exact add_le_add le_rfl (measureReal_mono (sdiff_subset_compl s B))
  have hpc : P.real C ≤ P.real s := measureReal_mono inter_subset_left
  have ht := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := G) (s := C))
    (measureReal_nonneg (μ := P) (s := Bᶜ))
  rw [probReal_compl_eq_one_sub hm] at ht
  have hgp := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := G) (s := B))
    (measureReal_nonneg (μ := P) (s := C))
  rw [hs.tvDist_eq, probReal_compl_eq_one_sub hs.measurableSet,
    probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hm]
  change _ ≤ 4 * e + _
  linarith

private theorem squeeze_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T U V W : ℕ → Ω → ℝ}
    (hl : TendstoInMeasure μ U atTop (fun _ => 0))
    (hp : TendstoInMeasure μ V atTop (fun _ => 0))
    (hq : TendstoInMeasure μ W atTop (fun _ => 0))
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, 0 ≤ T n ω ∧ T n ω ≤ 4 * U n ω + 2 * (V n ω + W n ω)) :
    TendstoInMeasure μ T atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hr : 0 < ε/8 := by linarith
  have hU := tendstoInMeasure_iff_dist.mp hl _ hr
  have hV := tendstoInMeasure_iff_dist.mp hp _ hr
  have hW := tendstoInMeasure_iff_dist.mp hq _ hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hU.add (hV.add hW)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with n hn
  let A := fun X : ℕ → Ω → ℝ => {ω | ε/8 ≤ dist (X n ω) 0}
  refine (measure_mono_ae (t := A U ∪ (A V ∪ A W)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  filter_upwards [hn] with ω hw hω
  change ε ≤ dist (T n ω) 0 at hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1] at hω
  change ε/8 ≤ dist (U n ω) 0 ∨ ε/8 ≤ dist (V n ω) 0 ∨ ε/8 ≤ dist (W n ω) 0
  simp only [Real.dist_eq, sub_zero]
  by_contra! hsmall
  linarith [hw.2, le_abs_self (U n ω),le_abs_self (V n ω),le_abs_self (W n ω)]
/-- Random posterior comparison. For example, use expanding compact balls for B
and translated normal reference densities g. Local L¹ approximation and the two
tail probabilities need only converge in probability. No global L¹ or TV
approximation is assumed. Conditional transfer for the setting of
Kleijn and van der Vaart (2012), Theorem 2.1 (p. 358). -/
theorem tendstoInMeasure_tvDist_of_local_density
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℕ → Ω → Measure E}
    [∀ n ω, IsProbabilityMeasure (p n ω)] [∀ n ω, IsProbabilityMeasure (q n ω)]
    {B : ℕ → Set E} (hm : ∀ n, MeasurableSet (B n))
    {f g : ℕ → Ω → E → ℝ} {Z : ℕ → Ω → ℝ}
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, Integrable (f n ω) ρ ∧ Integrable (g n ω) ρ ∧
      0 < Z n ω ∧
      (∀ s : Set E, MeasurableSet s → (p n ω).real s = (∫ x in s, f n ω x ∂ρ) / Z n ω) ∧
      ∀ s : Set E, MeasurableSet s → (q n ω).real s = ∫ x in s, g n ω x ∂ρ)
    (hl : TendstoInMeasure μ (fun n ω => ∫ x in B n, |f n ω x - g n ω x| ∂ρ)
      atTop (fun _ => 0))
    (hp : TendstoInMeasure μ (fun n ω => (p n ω).real (B n)ᶜ) atTop (fun _ => 0))
    (hq : TendstoInMeasure μ (fun n ω => (q n ω).real (B n)ᶜ) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => tvDist (p n ω) (q n ω)) atTop (fun _ => 0) := by
  refine squeeze_local hl hp hq ?_
  filter_upwards [h] with n hn
  filter_upwards [hn] with ω hw
  obtain ⟨hf,hg,hz,ha,hb⟩ := hw
  exact ⟨tvDist_nonneg, tvDist_le_local_density (hm n) hf hg hz ha hb⟩
end Econometrics.Inference
