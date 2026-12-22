module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Score replacement on a held-out fold

Each fold uses the product law of its own training data and evaluation observations.
The reassembly theorem works with an arbitrary common law across the folds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory Topology ENNReal

namespace Econometrics.Statistics.HeldOut

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- The held-out sum after removing its training-specific population mean. -/
noncomputable def centeredSum (P : Measure X) (score : T → X → ℝ) (m : ℕ)
    (t : T) (x : Fin m → X) : ℝ :=
  (Real.sqrt m)⁻¹ * ∑ j, (score t (x j) - ∫ y, score t y ∂P)

omit [MeasurableSpace T] in
/-- Conditional on any fixed training value, the held-out sum has mean zero and
variance equal to the variance of one score, when the fold is nonempty. -/
theorem centeredSum_mean_variance (P : Measure X) [IsProbabilityMeasure P]
    (score : T → X → ℝ) (m : ℕ) (hm : m ≠ 0) (t : T) (hs : MemLp (score t) 2 P) :
    let Q := Measure.pi (fun _ : Fin m => P)
    MemLp (centeredSum P score m t) 2 Q ∧
    (∫ x, centeredSum P score m t x ∂Q) = 0 ∧
    Var[centeredSum P score m t; Q] = Var[score t; P] := by
  dsimp only
  let f (x : X) := score t x - ∫ y, score t y ∂P
  let Q := Measure.pi (fun _ : Fin m => P)
  have hf : MemLp f 2 P := hs.sub (memLp_const _)
  have hEval (j : Fin m) : MemLp (fun x : Fin m → X => f (x j)) 2 Q :=
    hf.comp_measurePreserving (measurePreserving_eval _ j)
  have hL : MemLp (fun x : Fin m → X => ∑ j, f (x j)) 2 Q :=
    memLp_finsetSum _ (fun j _ => hEval j)
  have hi : (∫ x, f x ∂P) = 0 := by
    unfold f
    rw [integral_sub (hs.integrable (by norm_num)) (integrable_const _), integral_const]
    simp
  have hI (j : Fin m) : (∫ x : Fin m → X, f (x j) ∂Q) = 0 := by
    rw [← hi]
    let ev := measurePreserving_eval (fun _ : Fin m => P) j
    have ht : AEStronglyMeasurable f (Q.map (fun x : Fin m → X => x j)) := by
      rw [ev.map_eq]
      exact hf.aestronglyMeasurable
    have he := integral_map ev.measurable.aemeasurable ht
    rw [ev.map_eq] at he
    exact he.symm
  have hV : Var[f; P] = Var[score t; P] := variance_sub_const hs.aestronglyMeasurable _
  refine ⟨hL.const_mul _, ?_, ?_⟩
  · change (∫ x, (Real.sqrt m)⁻¹ * ∑ j, f (x j) ∂Q) = 0
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hEval j).integrable (by norm_num))]
    simp [hI]
  · change Var[fun x => (Real.sqrt m)⁻¹ * ∑ j, f (x j); Q] = _
    rw [variance_const_mul]
    have hsum : (fun x : Fin m → X => ∑ j, f (x j)) = ∑ j, (fun x => f (x j)) := by
      ext x; simp
    rw [hsum, variance_sum_pi (fun _ : Fin m => hf), hV, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), one_mul]

omit [MeasurableSpace T] in
/-- Chebyshev's bound for the centered, normalized fold at a fixed training value. -/
theorem centeredSum_tail (P : Measure X) [IsProbabilityMeasure P]
    (score : T → X → ℝ) (m : ℕ) (hm : m ≠ 0) (t : T) (hs : MemLp (score t) 2 P)
    (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin m => P)) {x | ε ≤ |centeredSum P score m t x|} ≤
      ENNReal.ofReal (Var[score t; P] / ε ^ 2) := by
  obtain ⟨hL, hMean, hVar⟩ := centeredSum_mean_variance P score m hm t hs
  have h := meas_ge_le_variance_div_sq hL hε
  simpa only [hMean, hVar, sub_zero] using h

/-- Splitting the training set into a bad event and its complement transfers a
uniform conditional tail bound to the joint experiment. -/
theorem joint_tail_le (P : Measure T) (Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (A : Set (T × X)) (hA : MeasurableSet A)
    (bad : Set T) (hBad : MeasurableSet bad) (b : ℝ≥0∞)
    (hSec : ∀ t ∉ bad, Q (Prod.mk t ⁻¹' A) ≤ b) :
    (P.prod Q) A ≤ P bad + b := by
  have hSplit : A ⊆ (bad ×ˢ (Set.univ : Set X)) ∪
      (A ∩ (badᶜ ×ˢ (Set.univ : Set X))) := by
    intro p hp
    by_cases ht : p.1 ∈ bad
    · exact Or.inl ⟨ht, Set.mem_univ _⟩
    · exact Or.inr ⟨hp, ht, Set.mem_univ _⟩
  apply (measure_mono hSplit).trans
  apply (measure_union_le _ _).trans
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_apply (hA.inter (hBad.compl.prod MeasurableSet.univ))]
  gcongr
  calc
    _ ≤ ∫⁻ _ : T, b ∂P := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ bad
      · have hz : Prod.mk t ⁻¹' (A ∩ (badᶜ ×ˢ (Set.univ : Set X))) = ∅ := by
          ext x
          simp [ht]
        simp [hz]
      · exact (measure_mono (μ := Q) (Set.preimage_mono Set.inter_subset_left)).trans (hSec t ht)
    _ = b := by simp

/-- An independent training and evaluation experiment inherits the conditional
Chebyshev bound. A measurable upper control on the score variance can be substituted. -/
theorem product_centeredSum_tail (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure T) [IsProbabilityMeasure R] (score : T → X → ℝ)
    (m : ℕ) (hm : m ≠ 0) (hScore : ∀ t, MemLp (score t) 2 P)
    (hMeas : Measurable (fun p : T × (Fin m → X) => centeredSum P score m p.1 p.2))
    (v : T → ℝ) (hv : Measurable v) (hLE : ∀ t, Var[score t; P] ≤ v t)
    (ε b : ℝ) (hε : 0 < ε) :
    (R.prod (Measure.pi (fun _ : Fin m => P)))
        {p | ε ≤ |centeredSum P score m p.1 p.2|} ≤
      R {t | b < v t} + ENNReal.ofReal (b / ε ^ 2) := by
  apply joint_tail_le _ _ _ (measurableSet_le measurable_const (continuous_abs.measurable.comp hMeas))
    _ (measurableSet_lt measurable_const hv)
  intro t ht
  apply (centeredSum_tail P score m hm t (hScore t) ε hε).trans
  have ht' : v t ≤ b := le_of_not_gt ht
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((hLE t).trans ht') (sq_nonneg _))

/-- Splitting an i.i.d. sample by a fixed fold gives the required product law.
The partition and its complement are reassessed separately for each fold. -/
theorem measurePreserving_split {ι : Type*} [Fintype ι] (P : Measure X) [IsProbabilityMeasure P]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) p)
      (Measure.pi (fun _ : ι => P))
      ((Measure.pi (fun _ : {i // p i} => P)).prod (Measure.pi (fun _ : {i // ¬ p i} => P))) :=
  measurePreserving_piEquivPiSubtypeProd _ p

/-- Conditional Chebyshev controls imply a vanishing centered fold error. This
uses convergence in probability of the conditional variance and permits unbounded
variance controls on rare training outcomes. -/
theorem tendstoInMeasure_centered_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (r v : ℕ → Ω → ℝ)
    (hv : TendstoInMeasure μ v atTop (fun _ => 0))
    (hTail : ∀ n ε b, 0 < ε → 0 < b →
      μ.real {ω | ε ≤ |r n ω|} ≤ μ.real {ω | b ≤ |v n ω|} + b / ε ^ 2) :
    TendstoInMeasure μ r atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hv ⊢
  simp only [sub_zero, Real.norm_eq_abs] at hv ⊢
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro a ha
    let b := (a / 2) * ε ^ 2
    have hb : 0 < b := mul_pos (half_pos ha) (sq_pos_of_pos hε)
    have hDiv : b / ε ^ 2 = a / 2 := mul_div_cancel_right₀ _ (sq_pos_of_pos hε).ne'
    filter_upwards [(hv b hb).eventually (gt_mem_nhds (half_pos ha))] with n hn
    exact (hTail n ε b hε hb).trans_lt (by rw [hDiv]; linarith)

open Econometrics.Statistics in
/-- A fixed finite number of probability-small fold errors remains negligible after
reassembly. Weights may be any deterministic bounded functions of the sample size,
including square roots of relative fold sizes. -/
theorem tendstoInMeasure_weighted_sum {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    {μ : Measure Ω} (r : K → ℕ → Ω → ℝ) (w : K → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k n, |w k n| ≤ C)
    (hr : ∀ k, TendstoInMeasure μ (r k) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ k, w k n * r k n ω) atTop (fun _ => 0) := by
  classical
  have hadd (f g : ℕ → Ω → ℝ) (hf : TendstoInMeasure μ f atTop (fun _ => 0))
      (hg : TendstoInMeasure μ g atTop (fun _ => 0)) :
      TendstoInMeasure μ (fun n ω => f n ω + g n ω) atTop (fun _ => 0) := by
    simpa only [add_zero] using tendstoInMeasure_continuousAt_const (f := fun p : ℝ × ℝ => p.1 + p.2)
      (tendstoInMeasure_prod_const hf hg) (continuous_fst.add continuous_snd).continuousAt
  have hOne (k : K) : TendstoInMeasure μ (fun n ω => w k n * r k n ω) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    have hpos : 0 < ε / (C + 1) := div_pos hε (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp (hr k) _ hpos) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hbad
    change ε ≤ dist (w k n * r k n ω) 0 at hbad
    change ε / (C + 1) ≤ dist (r k n ω) 0
    simp only [Real.dist_eq, sub_zero, abs_mul] at *
    rw [div_le_iff₀ (show 0 < C + 1 by positivity)]
    rw [mul_comm |r k n ω| (C + 1)]
    exact hbad.trans (mul_le_mul_of_nonneg_right
      ((hw k n).trans (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))) (abs_nonneg _))
  suffices ∀ s : Finset K, TendstoInMeasure μ (fun n ω => ∑ k ∈ s, w k n * r k n ω)
      atTop (fun _ => 0) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendstoInMeasure_iff_dist.mpr fun _ he => by simp [he.not_ge]
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact hadd _ _ (hOne k) ih

/-- For normalized centered sums the reassembly weight is the square root of
the fold's sample share. The scaled conditional bias uses the sample share. -/
theorem scaled_fold_average (n m : ℕ) (center bias : ℝ) :
    Real.sqrt n * ((m : ℝ) / n * (center + bias)) =
      (Real.sqrt m / Real.sqrt n) * (Real.sqrt m * center) +
        ((m : ℝ) / n) * (Real.sqrt n * bias) := by
  by_cases h : n = 0
  · simp [h]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
  have hsc : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hsm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hnScale : Real.sqrt n * ((m : ℝ) / n) = (m : ℝ) / Real.sqrt n := by
    field_simp
    calc
      _ = (m : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = _ := by rw [hsc]
  have hmScale : Real.sqrt m / Real.sqrt n * (Real.sqrt m * center) =
      ((m : ℝ) / Real.sqrt n) * center := by
    calc
      _ = ((Real.sqrt m * Real.sqrt m) / Real.sqrt n) * center := by ring
      _ = _ := by rw [hsm]
  calc
    _ = (Real.sqrt n * ((m : ℝ) / n)) * center + ((m : ℝ) / n) * (Real.sqrt n * bias) := by ring
    _ = _ := by rw [hnScale, hmScale]

/-- The aggregate learned-score replacement converges to zero once each
centered normalized fold error and scaled conditional bias does. -/
theorem tendstoInMeasure_scaled_fold_replacement {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    {μ : Measure Ω} (size : K → ℕ → ℕ) (center bias : K → ℕ → Ω → ℝ)
    (hsize : ∀ k n, size k n ≤ n)
    (hcenter : ∀ k, TendstoInMeasure μ
      (fun n ω => Real.sqrt (size k n) * center k n ω) atTop (fun _ => 0))
    (hbias : ∀ k, TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt n * bias k n ω) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt n * ∑ k, ((size k n : ℝ) / n) * (center k n ω + bias k n ω))
      atTop (fun _ => 0) := by
  have hRoot (k : K) (n : ℕ) : |Real.sqrt (size k n) / Real.sqrt n| ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))), one_mul]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (hsize k n))
  have hShare (k : K) (n : ℕ) : |((size k n : ℝ) / n)| ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), one_mul]
    exact Nat.cast_le.mpr (hsize k n)
  have h1 := tendstoInMeasure_weighted_sum (fun k n ω => Real.sqrt (size k n) * center k n ω)
    (fun k n => Real.sqrt (size k n) / Real.sqrt n) zero_le_one hRoot hcenter
  have h2 := tendstoInMeasure_weighted_sum (fun k n ω => Real.sqrt n * bias k n ω)
    (fun k n => (size k n : ℝ) / n) zero_le_one hShare hbias
  let plus (x : ℝ × ℝ) := x.1 + x.2
  have hPlus : Continuous plus := continuous_fst.add continuous_snd
  have h := Econometrics.Statistics.tendstoInMeasure_continuousAt_const (f := plus)
    (Econometrics.Statistics.tendstoInMeasure_prod_const h1 h2) hPlus.continuousAt
  simpa only [plus, zero_add, Finset.mul_sum, scaled_fold_average, Finset.sum_add_distrib] using h

end Econometrics.Statistics.HeldOut
