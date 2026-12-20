module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Finite misspecified posterior concentration

Compare Kleijn and van der Vaart
(2006), §2.4, Theorem 2.4 (arXiv:math/0607023, PDF pp. 13–14), on multiple minimizers. Here a finite sum and
the strong law suffice. No assertion about the split of probability among
equally good models follows from concentration on their union.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory InformationTheory Filter Real
open scoped Topology

namespace Econometrics.Inference.FiniteMisspecifiedBayes

variable {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
  {prior : Measure Θ} [IsProbabilityMeasure prior]

private theorem atom (s : Θ → ℝ) (t : Θ) :
    (prior.tilted s).real {t} = prior.real {t} * (exp (s t) / ∫ u, exp (s u) ∂prior) := by
  have hp := integral_exp_pos (show Integrable (fun u => exp (s u)) prior from Integrable.of_finite)
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_singleton, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (div_nonneg (exp_pos _).le hp.le))]

private theorem odds_bound (s : Θ → ℝ) (t b : Θ) (hb : 0 < prior.real {b}) :
    (prior.tilted s).real {t} ≤ prior.real {t} / prior.real {b} * exp (s t - s b) := by
  let : IsProbabilityMeasure (prior.tilted s) := isProbabilityMeasure_tilted Integrable.of_finite
  calc
    _ = prior.real {t} / prior.real {b} * exp (s t - s b) * (prior.tilted s).real {b} := by
      rw [atom, atom, exp_sub]
      have he := exp_pos (s b)
      have hp := integral_exp_pos (show Integrable (fun u => exp (s u)) prior from Integrable.of_finite)
      field_simp
    _ ≤ _ := mul_le_of_le_one_right
      (mul_nonneg (div_nonneg measureReal_nonneg hb.le) (exp_pos _).le) measureReal_le_one

/-- Pathwise finite analogue of Kleijn and van der Vaart (2006), §2.4, Theorem 2.4 (PDF pp. 13–14).
One supported maximizer suffices. The fit may have ties. -/
theorem tilted_concentration {s : ℕ → Θ → ℝ} {q : Θ → ℝ} {b : Θ}
    (hb : 0 < prior.real {b}) (hbest : ∀ t, q t ≤ q b)
    (h : ∀ t, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * s n t) atTop (𝓝 (q t))) :
    Tendsto (fun n => (prior.tilted (s n)).real {t | q t = q b}) atTop (𝓝 1) := by
  classical
  let bad := Finset.univ.filter (fun t => q t ≠ q b)
  have ht (t : Θ) (hm : t ∈ bad) :
      Tendsto (fun n => (prior.tilted (s n)).real {t}) atTop (𝓝 0) := by
    have hn := sub_neg.mpr (lt_of_le_of_ne (hbest t) (Finset.mem_filter.mp hm).2)
    have hd : Tendsto (fun n => s n t - s n b) atTop atBot := by
      refine (tendsto_natCast_atTop_atTop.atTop_mul_neg hn ((h t).sub (h b))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn'
      rw [← mul_sub, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn'.ne')]
    have hu := (Real.tendsto_exp_atBot.comp hd).const_mul (prior.real {t} / prior.real {b})
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => measureReal_nonneg) (fun n => odds_bound (s n) t b hb)
  have hsum := tendsto_finsetSum bad ht
  simp only [sum_measureReal_singleton, Finset.sum_const_zero] at hsum
  have he : {t | q t = q b} = (bad : Set Θ)ᶜ := by ext; simp [bad]
  have hp := hsum.const_sub 1
  rw [sub_zero] at hp
  refine hp.congr' (Eventually.of_forall fun n => ?_)
  let : IsProbabilityMeasure (prior.tilted (s n)) := isProbabilityMeasure_tilted Integrable.of_finite
  rw [he]
  exact (probReal_compl_eq_one_sub (μ := prior.tilted (s n)) (Finset.measurableSet bad)).symm

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Expected score identity. A common observation-only term k allows
ordinary log densities in place of log likelihood ratios. Finiteness of
the KL divergence is required before passing to its real value. -/
theorem logScore_eq_neg_kl {s k : X → ℝ} (hac : P ≪ Q)
    (hi : Integrable (llr P Q) P) (hk : Integrable k P)
    (hs : ∀ᵐ x ∂P, s x = llr Q P x + k x) :
    (∫ x, s x ∂P) = -(klDiv P Q).toReal + ∫ x, k x ∂P := by
  have he : s =ᵐ[P] (fun x => -(llr P Q x) + k x) := by
    filter_upwards [hs, neg_llr hac] with x hx hh
    exact hx.trans (congrArg (· + k x) hh.symm)
  rw [integral_congr_ae he, integral_add (show Integrable (fun x => -llr P Q x) P from hi.neg) hk, integral_neg,
    toReal_klDiv_of_measure_eq hac (by simp)]

/-- Finite misspecified Bayes, independent finite analogue of Kleijn and
van der Vaart (2006), §2.4, Theorem 2.4 (PDF pp. 13–14). The LLN is derived under the sampling law.
The conclusion concerns all KL minimizers, including ties. -/
theorem iid_kl_concentration {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X} (ind : iIndepFun Z μ) (law : ∀ i, HasLaw (Z i) P μ)
    (model : Θ → Measure X) [∀ t, IsProbabilityMeasure (model t)]
    (s : Θ → X → ℝ) (hm : ∀ t, Measurable (s t))
    (hac : ∀ t, P ≪ model t) (hi : ∀ t, Integrable (llr P (model t)) P)
    {k : X → ℝ} (hk : Integrable k P)
    (hs : ∀ t, ∀ᵐ x ∂P, s t x = llr (model t) P x + k x)
    {b : Θ} (hb : 0 < prior.real {b}) (hbest : ∀ t, klDiv P (model b) ≤ klDiv P (model t)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (prior.tilted (fun t => ∑ i ∈ Finset.range n, s t (Z i ω))).real
      {t | klDiv P (model t) = klDiv P (model b)}) atTop (𝓝 1) := by
  let q := fun t => ∫ x, s t x ∂P
  have hfin (t : Θ) := klDiv_ne_top (hac t) (hi t)
  have hq (t : Θ) : q t = -(klDiv P (model t)).toReal + ∫ x, k x ∂P :=
    logScore_eq_neg_kl (hac t) (hi t) hk (hs t)
  have opt (t : Θ) : q t ≤ q b := by
    rw [hq,hq]
    exact add_le_add_left (neg_le_neg (ENNReal.toReal_mono (hfin t) (hbest t))) _
  have eq : {t | klDiv P (model t) = klDiv P (model b)} = {t | q t = q b} := by
    ext t
    simp only [Set.mem_ofPred_eq, hq, add_left_inj, neg_inj]
    refine ⟨congrArg ENNReal.toReal, fun he => ?_⟩
    simpa only [ENNReal.ofReal_toReal (hfin t), ENNReal.ofReal_toReal (hfin b)] using congrArg ENNReal.ofReal he
  have ll (t : Θ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, s t (Z i ω)) atTop (𝓝 (q t)) := by
    have hst : Integrable (s t) P := by
      apply ((hi t).neg.add hk).congr
      filter_upwards [hs t,neg_llr (hac t)] with x hx hh
      exact (congrArg (· + k x) hh).trans hx.symm
    have hind := ind.comp (fun _ => s t) (fun _ => hm t)
    have hh := strong_law_ae (fun i => s t ∘ Z i) ((law 0).integrable_comp hst)
      (fun _ _ hij => hind.indepFun hij)
      (fun i => ((law i).identDistrib (law 0)).comp (hm t))
    rw [(law 0).integral_comp hst.aestronglyMeasurable] at hh
    exact hh
  rw [eq]
  filter_upwards [ae_all_iff.mpr ll] with ω hω
  exact tilted_concentration (s := fun n t => ∑ i ∈ Finset.range n, s t (Z i ω)) hb opt hω

end Econometrics.Inference.FiniteMisspecifiedBayes
