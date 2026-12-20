module

public import Mathlib.Probability.CentralLimitTheorem
public import Econometrics.Statistics.Sampling.IndependentFourthMoments
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FunProp
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field

/-! # Fixed-order U-statistics over injective ordered tuples -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory Topology

namespace Econometrics.Statistics.UStatistics

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- Each injection of the labeled kernel positions into the sample has equal weight. -/
noncomputable def statistic {k n : ℕ} (h : (Fin k → A) → ℝ) (X : ℕ → Ω → A)
    (ω : Ω) : ℝ :=
  (∑ e : Fin k ↪ Fin n, h (fun i => X (e i).val ω)) / Fintype.card (Fin k ↪ Fin n)

/-- The number of labeled samples with no repeated index. -/
theorem tupleCount (k n : ℕ) : Fintype.card (Fin k ↪ Fin n) = n.descFactorial k := by
  simp [Fintype.card_embedding_eq]

theorem finiteSample_measurePreserving {μ : Measure Ω} {ν : Measure A} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → A) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, μ.map (X i) = ν) {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (he : Function.Injective e) :
    MeasurePreserving (fun ω i => X (e i) ω) μ (Measure.pi fun _ : ι => ν) := by
  refine ⟨Measurable.of_eval fun i => hm _, ?_⟩
  rw [(hi.precomp he).map_fun_eq_pi_map (fun _ => (hm _).aemeasurable)]
  simp only [hd]

theorem tuple_measurePreserving {μ : Measure Ω} {ν : Measure A} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → A) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, μ.map (X i) = ν) {k n : ℕ} (e : Fin k ↪ Fin n) :
    MeasurePreserving (fun ω i => X (e i).val ω) μ (Measure.pi fun _ : Fin k => ν) :=
  finiteSample_measurePreserving X hm hi hd (fun i => (e i).val)
    (Fin.val_injective.comp e.injective)

/-- The U-statistic is unbiased for the kernel mean under the product observation law. -/
theorem integral_statistic {μ : Measure Ω} {ν : Measure A} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → A) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, μ.map (X i) = ν) {k n : ℕ} (hkn : k ≤ n) (h : (Fin k → A) → ℝ)
    (hh : Integrable h (Measure.pi fun _ : Fin k => ν)) :
    (∫ ω, statistic (n := n) h X ω ∂μ) = ∫ x, h x ∂(Measure.pi fun _ : Fin k => ν) := by
  classical
  unfold statistic
  rw [integral_div, integral_finsetSum]
  · have hTuple (e : Fin k ↪ Fin n) :
        (∫ ω, h (fun i => X (e i).val ω) ∂μ) = ∫ x, h x ∂(Measure.pi fun _ : Fin k => ν) := by
      have hp := tuple_measurePreserving X hm hi hd e
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable]
      rw [hp.map_eq]
      exact hh.aestronglyMeasurable
    simp_rw [hTuple]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
    rw [Ne, Nat.cast_eq_zero, tupleCount]
    exact (Nat.descFactorial_pos.mpr hkn).ne'
  · exact fun e _ => (tuple_measurePreserving X hm hi hd e).integrable_comp_of_integrable hh

/-- Separate one argument of the kernel from the other coordinates. -/
noncomputable def sectionAt {k : ℕ} (i : Fin (k + 1)) (x : A) (y : Fin k → A) :
    Fin (k + 1) → A :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i).symm (x, y)

/-- The first-order kernel score is the corresponding one-coordinate average minus the
kernel's unconditional mean. -/
noncomputable def firstProjection {k : ℕ} (ν : Measure A) (h : (Fin (k + 1) → A) → ℝ)
    (i : Fin (k + 1)) (x : A) : ℝ :=
  (∫ y, h (sectionAt i x y) ∂(Measure.pi fun _ : Fin k => ν)) -
    ∫ z, h z ∂(Measure.pi fun _ : Fin (k + 1) => ν)

/-- The average of the first-order kernel score is zero. -/
theorem integral_firstProjection {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hh : Integrable h (Measure.pi fun _ : Fin (k + 1) => ν))
    (i : Fin (k + 1)) :
    (∫ x, firstProjection ν h i x ∂ν) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i).symm e
  have hInt : Integrable (h ∘ e.symm) (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
    hmp.integrable_comp_of_integrable hh
  unfold firstProjection sectionAt
  change (∫ x, (∫ y, (h ∘ e.symm) (x, y) ∂(Measure.pi fun _ : Fin k => ν)) -
    ∫ z, h z ∂(Measure.pi fun _ : Fin (k + 1) => ν) ∂ν) = 0
  rw [integral_sub hInt.integral_prod_left (integrable_const _), integral_const, probReal_univ,
    one_smul, ← integral_prod _ hInt]
  change (∫ z, h (e.symm z) ∂(ν.prod (Measure.pi fun _ : Fin k => ν))) -
    (∫ z, h z ∂(Measure.pi fun _ : Fin (k + 1) => ν)) = 0
  rw [hmp.integral_comp' h, sub_self]

private theorem measurable_firstProjection {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h) (i : Fin (k + 1)) :
    Measurable (firstProjection ν h i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i
  have h : StronglyMeasurable (h ∘ e.symm) := (hm.comp e.symm.measurable).stronglyMeasurable
  exact h.integral_prod_right'.measurable.sub measurable_const

theorem memLp_firstProjection {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) (i : Fin (k + 1)) :
    MemLp (firstProjection ν h i) 2 ν := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i
  let ρ := Measure.pi fun _ : Fin k => ν
  have hF : MemLp (h ∘ e.symm) 2 (ν.prod ρ) :=
    hh.comp_measurePreserving ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i).symm e)
  have hMeas : StronglyMeasurable (h ∘ e.symm) := (hm.comp e.symm.measurable).stronglyMeasurable
  have hInt := hF.integrable_sq
  have hMarg : MemLp (fun x => ∫ y, (h ∘ e.symm) (x, y) ∂ρ) 2 ν := by
    refine (memLp_two_iff_integrable_sq hMeas.integral_prod_right'.aestronglyMeasurable).mpr ?_
    refine hInt.integral_prod_left.mono' (hMeas.integral_prod_right'.pow 2).aestronglyMeasurable ?_
    have hSections := hInt.prod_right_ae
    filter_upwards [hSections] with x hx
    have hxLp := (memLp_two_iff_integrable_sq (f := fun y => (h ∘ e.symm) (x, y))
      (hMeas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hV := variance_nonneg (fun y => (h ∘ e.symm) (x, y)) ρ
    rw [variance_eq_sub hxLp] at hV
    exact sub_nonneg.mp hV
  exact hMarg.sub (memLp_const _)

/-- The remainder after subtracting the mean and the sum of the single-coordinate scores. -/
noncomputable def remainderKernel {k : ℕ} (ν : Measure A) (h : (Fin (k + 1) → A) → ℝ)
    (z : Fin (k + 1) → A) : ℝ :=
  h z - (∫ x, h x ∂(Measure.pi fun _ : Fin (k + 1) => ν)) -
    ∑ i, firstProjection ν h i (z i)

theorem memLp_remainderKernel {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) :
    MemLp (remainderKernel ν h) 2 (Measure.pi fun _ : Fin (k + 1) => ν) :=
  (hh.sub (memLp_const _)).sub (memLp_finsetSum _ fun i _ =>
    (memLp_firstProjection hm hh i).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (k + 1) => ν) i))

@[simp] theorem sectionAt_same {k : ℕ} (i : Fin (k + 1)) (x : A) (y : Fin k → A) :
    sectionAt i x y i = x := by
  simp [sectionAt, MeasurableEquiv.piFinSuccAbove_symm_apply]

@[simp] theorem sectionAt_other {k : ℕ} (i : Fin (k + 1)) (j : Fin k) (x : A)
    (y : Fin k → A) : sectionAt i x y (i.succAbove j) = y j := by
  simp [sectionAt, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Integrating out all the arguments except one annihilates the remainder. -/
theorem integral_section_remainderKernel {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) (i : Fin (k + 1)) :
    ∀ᵐ x ∂ν, (∫ y, remainderKernel ν h (sectionAt i x y)
      ∂(Measure.pi fun _ : Fin k => ν)) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i
  let ρ := Measure.pi fun _ : Fin k => ν
  have hInt : Integrable (h ∘ e.symm) (ν.prod ρ) :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i).symm e).integrable_comp_of_integrable
      (hh.integrable (by norm_num))
  have hProj (j : Fin k) : Integrable (fun y : Fin k → A => firstProjection ν h (i.succAbove j) (y j)) ρ :=
    (measurePreserving_eval (fun _ : Fin k => ν) j).integrable_comp_of_integrable
      ((memLp_firstProjection hm hh _).integrable (by norm_num))
  filter_upwards [hInt.prod_right_ae] with x hX
  change Integrable (fun y => h (sectionAt i x y)) ρ at hX
  unfold remainderKernel
  simp_rw [i.sum_univ_succAbove, sectionAt_same, sectionAt_other]
  let H (y : Fin k → A) := h (sectionAt i x y)
  let C (_ : Fin k → A) := ∫ z, h z ∂(Measure.pi fun _ : Fin (k + 1) => ν)
  let P (_ : Fin k → A) := firstProjection ν h i x
  let Q (y : Fin k → A) := ∑ j, firstProjection ν h (i.succAbove j) (y j)
  have hQ : Integrable Q ρ := integrable_finsetSum _ fun j _ => hProj j
  have hC : Integrable C ρ := integrable_const _
  have hP : Integrable P ρ := integrable_const _
  change (∫ y, (H - C - (P + Q)) y ∂ρ) = 0
  rw [integral_sub' (hX.sub hC) (hP.add hQ), integral_sub' hX hC, integral_add' hP hQ]
  unfold C P Q
  rw [integral_finsetSum _ (fun j _ => hProj j)]
  have hz (j : Fin k) : (∫ y : Fin k → A, firstProjection ν h (i.succAbove j) (y j) ∂ρ) = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin k => ν) j
    change (∫ y : Fin k → A, firstProjection ν h (i.succAbove j) (y j)
      ∂(Measure.pi fun _ : Fin k => ν)) = 0
    rw [← integral_map hmp.measurable.aemeasurable, hmp.map_eq,
      integral_firstProjection (hh.integrable (by norm_num))]
    rw [hmp.map_eq]
    exact (measurable_firstProjection hm _).aestronglyMeasurable
  simp only [hz, Finset.sum_const_zero, add_zero, integral_const, probReal_univ, one_smul]
  exact sub_self _

/-- Fixing one coordinate of a tuple leaves an injective choice of the remaining coordinates
from the other sample indices. -/
private def fiberEquiv {k n : ℕ} (i : Fin (k + 1)) (j : Fin (n + 1)) :
    {e : Fin (k + 1) ↪ Fin (n + 1) // e i = j} ≃ (Fin k ↪ Fin n) where
  toFun e :=
    ((i.succAboveEmb.trans e.1).codRestrict {x | x ≠ j}
      (fun a ha => Fin.succAbove_ne i a (e.1.injective (ha.trans e.2.symm)))).trans
      (finSuccAboveEquiv j).symm.toEmbedding
  invFun f :=
    let g := f.trans j.succAboveEmb
    ⟨(finSuccEquiv' i).toEmbedding.trans
      (g.optionElim j (by rintro ⟨a, ha⟩; exact j.succAbove_ne (f a) ha)),
      by simp⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro p
    rcases eq_or_ne p i with rfl | hp
    · simp [e.2]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hp
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, finSuccEquiv'_succAbove,
        Function.Embedding.optionElim_apply, Option.elim'_some, Function.Embedding.codRestrict_apply]
      exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply _)
  right_inv f := by
    apply Function.Embedding.ext
    intro a
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.codRestrict_apply,
      Fin.succAboveEmb_apply, finSuccEquiv'_succAbove, Function.Embedding.optionElim_apply, Option.elim'_some]
    apply (finSuccAboveEquiv j).injective
    simp [finSuccAboveEquiv_apply]

/-- Every observation receives exactly the same weight in the average of a single
coordinate score. -/
theorem sum_coordinate {k n : ℕ} (i : Fin (k + 1)) (v : Fin (n + 1) → ℝ) :
    (∑ e : Fin (k + 1) ↪ Fin (n + 1), v (e i)) =
      (n.descFactorial k : ℝ) * ∑ j, v j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun e : Fin (k + 1) ↪ Fin (n + 1) => e i)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun e => v (e i))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (∑ e ∈ Finset.univ.filter (fun e : Fin (k + 1) ↪ Fin (n + 1) => e i = j),
        v (e i)) = ∑ _e ∈ Finset.univ.filter (fun e : Fin (k + 1) ↪ Fin (n + 1) => e i = j),
        v j from Finset.sum_congr rfl fun e he => congrArg v (Finset.mem_filter.mp he).2,
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast (show (Finset.univ.filter
      (fun e : Fin (k + 1) ↪ Fin (n + 1) => e i = j)).card = n.descFactorial k from by
    rw [← Fintype.subtype_card _ (p := fun e : Fin (k + 1) ↪ Fin (n + 1) => e i = j)
      (fun _ => by simp), Fintype.card_congr (fiberEquiv i j), tupleCount])

/-- The aggregate first-order score. Symmetric kernels give the kernel order times the
projection at any single coordinate. -/
noncomputable def linearScore {k : ℕ} (ν : Measure A) (h : (Fin (k + 1) → A) → ℝ) (x : A) : ℝ :=
  ∑ i, firstProjection ν h i x

theorem measurable_linearScore {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h) : Measurable (linearScore ν h) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_firstProjection hm i

theorem memLp_linearScore {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) : MemLp (linearScore ν h) 2 ν :=
  memLp_finsetSum _ fun i _ => memLp_firstProjection hm hh i

theorem integral_linearScore {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) :
    (∫ x, linearScore ν h x ∂ν) = 0 := by
  unfold linearScore
  rw [integral_finsetSum _ fun i _ => (memLp_firstProjection hm hh i).integrable (by norm_num)]
  simp [integral_firstProjection (hh.integrable (by norm_num))]

omit [MeasurableSpace Ω] in
/-- The exact finite-sample Hoeffding first projection. -/
theorem statistic_decomposition {k n : ℕ} (hk : k ≤ n) (ν : Measure A)
    (h : (Fin (k + 1) → A) → ℝ) (X : ℕ → Ω → A) (ω : Ω) :
    statistic (n := n + 1) h X ω - (∫ z, h z ∂(Measure.pi fun _ : Fin (k + 1) => ν)) =
      (∑ j : Fin (n + 1), linearScore ν h (X j.val ω)) / (n + 1 : ℕ) +
      statistic (n := n + 1) (remainderKernel ν h) X ω := by
  let θ := ∫ z, h z ∂(Measure.pi fun _ : Fin (k + 1) => ν)
  have hN : (n.descFactorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hp (z : Fin (k + 1) → A) :
      h z = θ + (∑ i, firstProjection ν h i (z i)) + remainderKernel ν h z := by
    unfold remainderKernel
    dsimp [θ]
    ring
  have hsum :
      (∑ e : Fin (k + 1) ↪ Fin (n + 1), ∑ i, firstProjection ν h i (X (e i).val ω)) =
        (n.descFactorial k : ℝ) * ∑ j : Fin (n + 1), linearScore ν h (X j.val ω) := by
    rw [Finset.sum_comm]
    simp_rw [fun i : Fin (k + 1) => sum_coordinate i (fun j : Fin (n + 1) =>
      firstProjection ν h i (X j.val ω))]
    rw [← Finset.mul_sum, Finset.sum_comm]
    rfl
  unfold statistic
  rw [show (∑ e : Fin (k + 1) ↪ Fin (n + 1), h (fun i => X (e i).val ω)) =
      ∑ e : Fin (k + 1) ↪ Fin (n + 1), (θ +
        (∑ i, firstProjection ν h i (X (e i).val ω)) +
        remainderKernel ν h (fun i => X (e i).val ω)) from Finset.sum_congr rfl fun e _ => hp _]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tupleCount, Nat.succ_descFactorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  dsimp [θ]
  field_simp [hN, hn]
  ring

/-- The degenerate kernel has zero conditional expectation given any one observation
in its product experiment. -/
theorem condExp_remainderKernel {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) (i : Fin (k + 1)) :
    let π := Measure.pi fun _ : Fin (k + 1) => ν
    let m := MeasurableSpace.comap (fun z : Fin (k + 1) → A => z i) inferInstance
    π[remainderKernel ν h | m] =ᵐ[π] 0 := by
  classical
  dsimp only
  let π := Measure.pi fun _ : Fin (k + 1) => ν
  let ρ := Measure.pi fun _ : Fin k => ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i
  let R := remainderKernel ν h
  have hmp : MeasurePreserving e.symm (ν.prod ρ) π :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i).symm e
  have heval : Measurable[MeasurableSpace.pi] (fun z : Fin (k + 1) → A => z i) :=
    measurable_pi_apply i
  have hmle : MeasurableSpace.comap (fun z : Fin (k + 1) → A => z i) inferInstance ≤
      MeasurableSpace.pi := heval.comap_le
  have hR : Integrable R π := (memLp_remainderKernel hm hh).integrable (by norm_num)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmle hR
    (g := 0) (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rintro _ ⟨S, hS, rfl⟩ _
  let T := (fun z : Fin (k + 1) → A => z i) ⁻¹' S
  have hT : MeasurableSet[MeasurableSpace.pi] T := heval hS
  have hIT := hmp.integrable_comp_of_integrable (hR.indicator hT)
  change (∫ z in T, (0 : ℝ) ∂π) = ∫ z in T, R z ∂π
  rw [integral_zero, ← integral_indicator hT, ← hmp.integral_comp' (T.indicator R)]
  change 0 = ∫ z, (T.indicator R ∘ e.symm) z ∂(ν.prod ρ)
  rw [integral_prod _ hIT]
  symm
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [integral_section_remainderKernel hm hh i] with x hx
  change (∫ y, T.indicator R (sectionAt i x y) ∂ρ) = 0
  by_cases hxs : x ∈ S
  · simpa [T, Set.indicator_of_mem, hxs, R] using hx
  · simp [T, Set.indicator_of_notMem, hxs]

private theorem integral_comp_measurePreserving {B : Type*} [MeasurableSpace B]
    {μ : Measure Ω} {η : Measure B} {T : Ω → B} (hT : MeasurePreserving T μ η)
    {f : B → ℝ} (hf : AEStronglyMeasurable f η) :
    (∫ ω, f (T ω) ∂μ) = ∫ x, f x ∂η := by
  rw [← hT.map_eq] at hf ⊢
  exact (integral_map hT.measurable.aemeasurable hf).symm

theorem integral_remainderKernel {k : ℕ} {ν : Measure A} [IsProbabilityMeasure ν]
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν)) :
    (∫ z, remainderKernel ν h z ∂(Measure.pi fun _ : Fin (k + 1) => ν)) = 0 := by
  let i : Fin (k + 1) := 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i
  let ρ := Measure.pi fun _ : Fin k => ν
  have hmp : MeasurePreserving e.symm (ν.prod ρ) (Measure.pi fun _ : Fin (k + 1) => ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i).symm e
  have hInt := (memLp_remainderKernel hm hh).integrable (by norm_num)
  rw [← integral_comp_measurePreserving hmp hInt.aestronglyMeasurable]
  have hp := hmp.integrable_comp_of_integrable hInt
  change (∫ a, (remainderKernel ν h ∘ e.symm) a ∂(ν.prod ρ)) = 0
  rw [integral_prod _ hp]
  exact (integral_congr_ae (integral_section_remainderKernel hm hh i)).trans (integral_zero _ _)

/-- Disjoint tuples have independent kernel evaluations, hence the degenerate remainders
have zero cross moment. -/
theorem integral_remainder_mul_of_disjoint {μ : Measure Ω} {ν : Measure A}
    [IsProbabilityMeasure ν] (X : ℕ → Ω → A) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hd : ∀ i, μ.map (X i) = ν) {k n : ℕ}
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν))
    (e f : Fin (k + 1) ↪ Fin n) (hdis : ∀ i j, e i ≠ f j) :
    (∫ ω, remainderKernel ν h (fun i => X (e i).val ω) *
      remainderKernel ν h (fun i => X (f i).val ω) ∂μ) = 0 := by
  let π := Measure.pi fun _ : Fin (k + 1) => ν
  let r := remainderKernel ν h
  let z : Fin (k + 1) ⊕ Fin (k + 1) → ℕ :=
    Sum.elim (fun i => (e i).val) (fun j => (f j).val)
  have hz : Function.Injective z := by
    rintro (i | i) (j | j) hzij
    · exact congrArg Sum.inl (e.injective (Fin.ext hzij))
    · exact (hdis i j (Fin.ext hzij)).elim
    · exact (hdis j i (Fin.ext hzij.symm)).elim
    · exact congrArg Sum.inr (f.injective (Fin.ext hzij))
  have hPair : MeasurePreserving
      (fun ω => ((fun i => X (e i).val ω), (fun i => X (f i).val ω))) μ (π.prod π) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => ν)).comp
      (finiteSample_measurePreserving X hX hi hd z hz)
  have hr := memLp_remainderKernel hm hh
  have hp : AEStronglyMeasurable (fun a : (Fin (k + 1) → A) × (Fin (k + 1) → A) =>
      r a.1 * r a.2) (π.prod π) :=
    (hr.comp_measurePreserving (measurePreserving_fst (μ := π) (ν := π))).aestronglyMeasurable.mul
      (hr.comp_measurePreserving (measurePreserving_snd (μ := π) (ν := π))).aestronglyMeasurable
  rw [integral_comp_measurePreserving hPair hp, integral_prod_mul r r]
  unfold r
  rw [integral_remainderKernel hm hh, zero_mul]

/-- Tuples sharing exactly one index have vanishing cross moment. After splitting out
the common index, the two remaining sets of observations have product law, so their
conditional means multiply by Fubini. -/
theorem integral_remainder_mul_of_single_overlap {μ : Measure Ω} {ν : Measure A}
    [IsProbabilityMeasure ν] (X : ℕ → Ω → A) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hd : ∀ i, μ.map (X i) = ν) {k n : ℕ}
    {h : (Fin (k + 1) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 1) => ν))
    (e f : Fin (k + 1) ↪ Fin n) (p q : Fin (k + 1)) (heq : e p = f q)
    (hone : ∀ i j, e i = f j → i = p ∧ j = q) :
    (∫ ω, remainderKernel ν h (fun i => X (e i).val ω) *
      remainderKernel ν h (fun i => X (f i).val ω) ∂μ) = 0 := by
  let ρ := Measure.pi fun _ : Fin k => ν
  let r := remainderKernel ν h
  let z : Unit ⊕ (Fin k ⊕ Fin k) → ℕ :=
    Sum.elim (fun _ => (e p).val)
      (Sum.elim (fun i => (e (p.succAbove i)).val) (fun j => (f (q.succAbove j)).val))
  have hz : Function.Injective z := by
    rintro (_ | (i | i)) (_ | (j | j)) h
    · rfl
    · exact (Fin.succAbove_ne p j (e.injective (Fin.ext h)).symm).elim
    · exact (Fin.succAbove_ne q j (hone _ _ (Fin.ext h)).2).elim
    · exact (Fin.succAbove_ne p i (e.injective (Fin.ext h))).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.succAbove_right_injective (e.injective (Fin.ext h)))
    · exact (Fin.succAbove_ne p i (hone _ _ (Fin.ext h)).1).elim
    · exact (Fin.succAbove_ne q i (hone _ _ (Fin.ext h.symm)).2).elim
    · exact (Fin.succAbove_ne p j (hone _ _ (Fin.ext h.symm)).1).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.succAbove_right_injective (f.injective (Fin.ext h)))
  let T (ω : Ω) : A × ((Fin k → A) × (Fin k → A)) :=
    (X (e p).val ω, (fun i => X (e (p.succAbove i)).val ω, fun j => X (f (q.succAbove j)).val ω))
  have hT : MeasurePreserving T μ (ν.prod (ρ.prod ρ)) :=
    ((measurePreserving_eval (fun _ : Unit => ν) ()).prod
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => ν))).comp
      ((measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ (Fin k ⊕ Fin k) => ν)).comp
        (finiteSample_measurePreserving X hX hi hd z hz))
  let F : A × ((Fin k → A) × (Fin k → A)) → ℝ :=
    fun a => r (sectionAt p a.1 a.2.1) * r (sectionAt q a.1 a.2.2)
  have hφ (i : Fin (k + 1)) : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) i).symm
      (ν.prod ρ) (Measure.pi fun _ : Fin (k + 1) => ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i).symm _
  have hpL : MeasurePreserving (fun a : A × ((Fin k → A) × (Fin k → A)) => (a.1, a.2.1))
      (ν.prod (ρ.prod ρ)) (ν.prod ρ) :=
    (MeasurePreserving.id ν).prod measurePreserving_fst
  have hpR : MeasurePreserving (fun a : A × ((Fin k → A) × (Fin k → A)) => (a.1, a.2.2))
      (ν.prod (ρ.prod ρ)) (ν.prod ρ) :=
    (MeasurePreserving.id ν).prod measurePreserving_snd
  have hr := memLp_remainderKernel hm hh
  have hF : Integrable F (ν.prod (ρ.prod ρ)) :=
    (hr.comp_measurePreserving ((hφ p).comp hpL)).integrable_mul
      (hr.comp_measurePreserving ((hφ q).comp hpR))
  have heS (ω : Ω) : sectionAt p (T ω).1 (T ω).2.1 = fun i => X (e i).val ω := by
    ext i
    rcases eq_or_ne i p with rfl | hne
    · exact sectionAt_same _ _ _
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact sectionAt_other _ _ _ _
  have hfS (ω : Ω) : sectionAt q (T ω).1 (T ω).2.2 = fun i => X (f i).val ω := by
    ext i
    rcases eq_or_ne i q with rfl | hne
    · rw [sectionAt_same]
      exact congrArg (fun x : Fin n => X x.val ω) heq
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact sectionAt_other _ _ _ _
  calc
    _ = ∫ ω, F (T ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [F, heS, hfS, r])
    _ = ∫ a, F a ∂(ν.prod (ρ.prod ρ)) := integral_comp_measurePreserving hT hF.aestronglyMeasurable
    _ = 0 := by
      rw [integral_prod _ hF]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [integral_section_remainderKernel hm hh p] with a ha
      change (∫ z, r (sectionAt p a z.1) * r (sectionAt q a z.2) ∂(ρ.prod ρ)) = 0
      rw [integral_prod_mul (fun y => r (sectionAt p a y)) (fun y => r (sectionAt q a y))]
      unfold r
      rw [ha, zero_mul]

private theorem fiberEquiv_eval {k n : ℕ} (i : Fin (k + 1)) (j : Fin (n + 1))
    (e : {e : Fin (k + 1) ↪ Fin (n + 1) // e i = j}) (a : Fin k) :
    ((finSuccAboveEquiv j) (fiberEquiv i j e a)).val = e.1 (i.succAbove a) := by
  change ((finSuccAboveEquiv j) ((finSuccAboveEquiv j).symm _)).val = _
  rw [(finSuccAboveEquiv j).apply_symm_apply]
  rfl

private noncomputable def overlapNeighbors {k n : ℕ} (e : Fin (k + 2) ↪ Fin (n + 2)) :
    Finset (Fin (k + 2) ↪ Fin (n + 2)) := by
  classical
  exact Finset.univ.filter fun f =>
    ∃ (p : Fin (k + 2)) (q : Fin (k + 1)) (i j : Fin (k + 2)),
      f p = e i ∧ f (p.succAbove q) = e j

private theorem card_twoFixed_le {k n : ℕ} (p : Fin (k + 2)) (q : Fin (k + 1))
    (x y : Fin (n + 2)) :
    (Finset.univ.filter
      (fun f : Fin (k + 2) ↪ Fin (n + 2) => f p = x ∧ f (p.succAbove q) = y)).card ≤
      n.descFactorial k := by
  classical
  let P := fun f : Fin (k + 2) ↪ Fin (n + 2) => f p = x ∧ f (p.succAbove q) = y
  by_cases hxy : y = x
  · have hEmpty : Finset.univ.filter P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro f hf
      have h := (Finset.mem_filter.mp hf).2
      exact Fin.succAbove_ne p q (f.injective (h.2.trans (hxy.trans h.1.symm))))
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  let j := (finSuccAboveEquiv x).symm ⟨y, hxy⟩
  let F (f : Subtype P) : {g : Fin (k + 1) ↪ Fin (n + 1) // g q = j} :=
    ⟨fiberEquiv p x ⟨f.1, f.2.1⟩,
      (finSuccAboveEquiv x).injective (Subtype.ext (by
        rw [fiberEquiv_eval, f.2.2]
        exact (congrArg Subtype.val ((finSuccAboveEquiv x).apply_symm_apply ⟨y, hxy⟩)).symm))⟩
  have hF : Function.Injective F := by
    intro f g hfg
    apply Subtype.ext
    have hh := (fiberEquiv p x).injective (congrArg Subtype.val hfg)
    exact congrArg (fun z : {e : Fin (k + 2) ↪ Fin (n + 2) // e p = x} => z.1) hh
  rw [← Fintype.subtype_card _ (p := P) (fun _ => by simp [P]), ← tupleCount]
  exact Fintype.card_le_of_injective (fiberEquiv q j ∘ F) ((fiberEquiv q j).injective.comp hF)

private theorem card_overlapNeighbors_le {k n : ℕ} (e : Fin (k + 2) ↪ Fin (n + 2)) :
    (overlapNeighbors e).card ≤ (k + 2) ^ 4 * n.descFactorial k := by
  classical
  let choices := Fin (k + 2) × Fin (k + 1) × Fin (k + 2) × Fin (k + 2)
  let T (a : choices) := Finset.univ.filter
    (fun f : Fin (k + 2) ↪ Fin (n + 2) => f a.1 = e a.2.2.1 ∧ f (a.1.succAbove a.2.1) = e a.2.2.2)
  have hCover : overlapNeighbors e ⊆ Finset.univ.biUnion T := by
    intro f hf
    obtain ⟨p, q, i, j, hp, hq⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨(p, q, i, j), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp, hq⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hCover
    _ ≤ ∑ a, (T a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : choices, n.descFactorial k := Finset.sum_le_sum fun a _ => card_twoFixed_le _ _ _ _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, choices]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ (k + 2) * ((k + 2) * ((k + 2) * (k + 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = (k + 2)^4 := by ring

/-- The squared degenerate term is at most a fixed constant times the inverse number of
ordered distinct sample pairs, under the same i.i.d. law and square-integrable kernel. -/
theorem integral_remainderStatistic_sq_le {μ : Measure Ω} {ν : Measure A}
    [IsProbabilityMeasure ν] (X : ℕ → Ω → A) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hd : ∀ i, μ.map (X i) = ν) {k n : ℕ} (hkn : k ≤ n)
    {h : (Fin (k + 2) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 2) => ν)) :
    (∫ ω, statistic (n := n + 2) (remainderKernel ν h) X ω ^ 2 ∂μ) ≤
      ((k + 2 : ℕ) : ℝ) ^ 4 * (∫ x, remainderKernel ν h x ^ 2 ∂(Measure.pi fun _ : Fin (k + 2) => ν)) /
        (((n + 2 : ℕ) : ℝ) * (n + 1 : ℕ)) := by
  classical
  let Y (e : Fin (k + 2) ↪ Fin (n + 2)) (ω : Ω) := remainderKernel ν h (fun i => X (e i).val ω)
  let M := ∫ x, remainderKernel ν h x ^ 2 ∂(Measure.pi fun _ : Fin (k + 2) => ν)
  let D := (k + 2) ^ 4 * n.descFactorial k
  have hLp (e : Fin (k + 2) ↪ Fin (n + 2)) : MemLp (Y e) 2 μ :=
    (memLp_remainderKernel hm hh).comp_measurePreserving (tuple_measurePreserving X hX hi hd e)
  have hDiag (e : Fin (k + 2) ↪ Fin (n + 2)) : (∫ ω, Y e ω ^ 2 ∂μ) ≤ M :=
    (integral_comp_measurePreserving (tuple_measurePreserving X hX hi hd e)
      (memLp_remainderKernel hm hh).integrable_sq.aestronglyMeasurable).le
  have hCross (e f : Fin (k + 2) ↪ Fin (n + 2)) (hf : f ∉ overlapNeighbors e) :
      (∫ ω, Y e ω * Y f ω ∂μ) = 0 := by
    by_cases hEx : ∃ i j, e i = f j
    · obtain ⟨p, q, heq⟩ := hEx
      refine integral_remainder_mul_of_single_overlap X hX hi hd hm hh e f p q heq ?_
      intro i j hij
      by_cases hj : j = q
      · subst j
        exact ⟨e.injective (hij.trans heq.symm), rfl⟩
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj
        exact (hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, a, p, i,
          heq.symm, (congrArg f ha).trans hij.symm⟩)).elim
    · exact integral_remainder_mul_of_disjoint X hX hi hd hm hh e f
        (fun i j hij => hEx ⟨i, j, hij⟩)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hs := second_moment_sum_le_of_support Y Finset.univ overlapNeighbors D M hM
    (fun e _ => hLp e) (fun e _ => card_overlapNeighbors_le e)
    (fun e _ f _ => hCross e f) (fun e _ => hDiag e)
  have hF : (Fintype.card (Fin (k + 2) ↪ Fin (n + 2)) : ℝ) =
      ((n + 2 : ℕ) : ℝ) * (n + 1 : ℕ) * (n.descFactorial k : ℝ) := by
    rw [tupleCount, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    push_cast
    ring
  have hP : 0 < (n.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)
  change (∫ ω, ((∑ e, Y e ω) / Fintype.card (Fin (k + 2) ↪ Fin (n + 2))) ^ 2 ∂μ) ≤ _
  simp_rw [div_pow, integral_div, hF]
  change _ ≤ ((k + 2 : ℕ) : ℝ) ^ 4 * M / _
  refine (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans ?_
  simp only [Finset.card_univ, hF, D, Nat.cast_mul, Nat.cast_pow]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [ne_of_gt hP, hn1, hn2]
  exact le_rfl

private theorem memLp_statistic {μ : Measure Ω} {ν : Measure A} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, μ.map (X i) = ν) {k n : ℕ} {h : (Fin k → A) → ℝ}
    (hh : MemLp h 2 (Measure.pi fun _ : Fin k => ν)) : MemLp (statistic (n := n) h X) 2 μ := by
  unfold statistic
  have hp : MemLp (fun ω => ∑ e : Fin k ↪ Fin n, h (fun i => X (e i).val ω)) 2 μ :=
    memLp_finsetSum _ fun e _ => hh.comp_measurePreserving (tuple_measurePreserving X hX hi hd e)
  simpa only [div_eq_inv_mul] using hp.const_mul ((Fintype.card (Fin k ↪ Fin n) : ℝ)⁻¹)

/-- Square-root-n times the degenerate statistic vanishes in probability. -/
theorem remainderStatistic_tendstoInMeasure {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure A} [IsProbabilityMeasure ν] (X : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hd : ∀ i, μ.map (X i) = ν)
    {k : ℕ} {h : (Fin (k + 2) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 2) => ν)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n * statistic (n := n) (remainderKernel ν h) X ω)
      atTop (fun _ => 0) := by
  have hLp (n : ℕ) : MemLp (statistic (n := n) (remainderKernel ν h) X) 2 μ :=
    memLp_statistic X hX hi hd (memLp_remainderKernel hm hh)
  apply tendstoInMeasure_of_integral_square
  · exact fun n => ((hLp n).const_mul _).integrable_sq
  · let M := ((k + 2 : ℕ) : ℝ) ^ 4 *
      ∫ x, remainderKernel ν h x ^ 2 ∂(Measure.pi fun _ : Fin (k + 2) => ν)
    have hlim : Tendsto (fun n : ℕ => M / ((n : ℝ) - 1)) atTop (𝓝 0) := by
      have hdiv := (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul M
      simpa only [div_eq_mul_inv, mul_zero, sub_eq_add_neg, Function.comp_apply] using hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with N hN
    obtain ⟨n, hn⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    subst N
    have he : k ≤ n := by omega
    simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (integral_remainderStatistic_sq_le X hX hi hd he hm hh)
      (Nat.cast_nonneg _)).trans
    change ((n + 2 : ℕ) : ℝ) * (M / (((n + 2 : ℕ) : ℝ) * (n + 1 : ℕ))) ≤
      M / (((n + 2 : ℕ) : ℝ) - 1)
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
    rw [h3]
    field_simp
    exact le_rfl

/-- Under primitive i.i.d. and kernel moment assumptions, the original statistic has the
Gaussian limit with variance equal to the variance of its aggregate first-order score.
The Gaussian with zero variance is the point mass at zero. -/
theorem statistic_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure A} [IsProbabilityMeasure ν]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] (X : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hd : ∀ i, μ.map (X i) = ν)
    {k : ℕ} {h : (Fin (k + 2) → A) → ℝ} (hm : Measurable h)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin (k + 2) => ν)) (Z : Ω' → ℝ)
    (hZ : HasLaw Z (gaussianReal 0 (Var[linearScore ν h; ν]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (statistic (n := n) h X ω - ∫ x, h x ∂(Measure.pi fun _ : Fin (k + 2) => ν)))
      atTop Z (fun _ => μ) μ' := by
  let L := linearScore ν h
  let S (i : ℕ) := L ∘ X i
  have hL := measurable_linearScore hm (ν := ν)
  have hS (i : ℕ) : MeasurePreserving (X i) μ ν := ⟨hX i, hd i⟩
  have hS0 : (∫ ω, S 0 ω ∂μ) = 0 :=
    (integral_comp_measurePreserving (hS 0) hL.aestronglyMeasurable).trans
      (integral_linearScore hm hh)
  have hvar : Var[S 0; μ] = Var[L; ν] := by
    have hIdent : IdentDistrib (S 0) L μ ν :=
      ⟨(hL.comp (hX 0)).aemeasurable, hL.aemeasurable, by
        rw [← Measure.map_map hL (hX 0), hd 0]⟩
    exact hIdent.variance_eq
  have hI : ∀ i, IdentDistrib (S i) (S 0) μ μ :=
    fun i => (show IdentDistrib (X i) (X 0) μ μ from
      ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hd i).trans (hd 0).symm⟩).comp hL
  have hZ' : HasLaw Z (gaussianReal 0 (Var[S 0; μ]).toNNReal) μ' := by rwa [hvar]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ'
    ((memLp_linearScore hm hh).comp_measurePreserving (hS 0))
    (hi.comp (fun _ => L) (fun _ => hL)) hI
  change (∫ ω, S 0 ω ∂μ) = 0 at hS0
  simp only [hS0, mul_zero, sub_zero] at hclt
  have hmR (n : ℕ) : AEMeasurable (fun ω => Real.sqrt n *
      statistic (n := n) (remainderKernel ν h) X ω) μ :=
    ((memLp_statistic X hX hi hd (n := n) (memLp_remainderKernel hm hh)).const_mul _).aemeasurable
  have hSum := hclt.add_of_tendstoInMeasure_const
    (remainderStatistic_tendstoInMeasure X hX hi hd hm hh) hmR
  simp only [add_zero] at hSum
  refine ⟨fun n => ((memLp_statistic X hX hi hd (n := n) hh).sub
    (memLp_const _)).aemeasurable.const_mul _, hZ.aemeasurable, ?_⟩
  refine hSum.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 2)] with N hN
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  subst N
  apply Subtype.ext
  apply Measure.map_congr
  refine Eventually.of_forall fun ω => ?_
  simp only [statistic_decomposition (show k + 1 ≤ n by omega), Pi.add_apply,
    Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => linearScore ν h (X j ω))]
  have hs : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
  have hSq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  change (Real.sqrt ((n : ℝ) + 1))⁻¹ * (∑ j ∈ Finset.range (n + 1), L (X j ω)) +
      Real.sqrt ((n : ℝ) + 1) * statistic (n := n + 1) (remainderKernel ν h) X ω =
    Real.sqrt ((n : ℝ) + 1) * ((∑ j ∈ Finset.range (n + 1), L (X j ω)) / ((n : ℝ) + 1) +
      statistic (n := n + 1) (remainderKernel ν h) X ω)
  conv_rhs => rw [← hSq]
  field_simp
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

/-- Coordinate symmetry makes every position's one-coordinate score the same. -/
theorem firstProjection_eq_of_symmetric {k : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (h : (Fin (k + 1) → A) → ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) z, h (z ∘ σ) = h z)
    (i j : Fin (k + 1)) (x : A) : firstProjection ν h i x = firstProjection ν h j x := by
  classical
  let σ := Equiv.swap i j
  let φ : {a : Fin (k + 1) // a ≠ i} ≃ {a : Fin (k + 1) // a ≠ j} :=
    σ.subtypeEquiv fun a => by
      change a ≠ i ↔ σ a ≠ j
      rw [← show σ i = j by simp [σ], σ.injective.ne_iff]
  let τ := (finSuccAboveEquiv i).trans (φ.trans (finSuccAboveEquiv j).symm)
  have hτ (a : Fin k) : j.succAbove (τ a) = σ (i.succAbove a) := by
    change ((finSuccAboveEquiv j) ((finSuccAboveEquiv j).symm (φ (finSuccAboveEquiv i a)))).val = _
    rw [(finSuccAboveEquiv j).apply_symm_apply]
    rfl
  have hEq (y : Fin k → A) : sectionAt i x (y ∘ τ) = sectionAt j x y ∘ σ := by
    ext a
    rcases eq_or_ne a i with rfl | ha
    · simp [σ]
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      rw [sectionAt_other]
      change y (τ b) = sectionAt j x y (σ (i.succAbove b))
      rw [← hτ b, sectionAt_other]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => A) τ
  have he := measurePreserving_piCongrLeft (fun _ : Fin k => ν) τ
  have hInt := (he.symm e).integral_comp' (fun y => h (sectionAt i x y))
  unfold firstProjection
  congr 1
  refine hInt.symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change h (sectionAt i x (y ∘ τ)) = h (sectionAt j x y)
    rw [hEq, hs]

/-- For a symmetric kernel of order k + 1, the exact limiting variance is
(k + 1)² times the variance of the single-coordinate score. -/
theorem variance_linearScore_of_symmetric {k : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (h : (Fin (k + 1) → A) → ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) z, h (z ∘ σ) = h z)
    (i : Fin (k + 1)) :
    Var[linearScore ν h; ν] = ((k + 1 : ℕ) : ℝ) ^ 2 * Var[firstProjection ν h i; ν] := by
  have hL : linearScore ν h = fun x => ((k + 1 : ℕ) : ℝ) * firstProjection ν h i x := by
    ext x
    unfold linearScore
    simp_rw [fun j => firstProjection_eq_of_symmetric ν h hs j i x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hL, variance_const_mul]

omit [MeasurableSpace Ω] [MeasurableSpace A] in
/-- At order one the entire statistic is its first-order projection, the ordinary sample
mean of a coordinate transform. -/
theorem statistic_orderOne {n : ℕ} (h : A → ℝ) (X : ℕ → Ω → A) (ω : Ω) :
    statistic (n := n) (fun z : Fin 1 → A => h (z 0)) X ω =
      (∑ j ∈ Finset.range n, h (X j ω)) / n := by
  unfold statistic
  have hs :=
    Fintype.sum_equiv (Equiv.uniqueEmbeddingEquivResult : (Fin 1 ↪ Fin n) ≃ Fin n)
      (fun e => h (X (e 0).val ω)) (fun j => h (X j.val ω)) (fun _ => rfl)
  rw [hs, Fin.sum_univ_eq_sum_range (fun j => h (X j ω)), Fintype.card_embedding_eq_of_unique,
    Fintype.card_fin]

theorem statistic_orderOne_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure A} [IsProbabilityMeasure ν]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] (X : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hd : ∀ i, μ.map (X i) = ν)
    (h : A → ℝ) (hm : Measurable h) (hh : MemLp h 2 ν)
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 (Var[h; ν]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (statistic (n := n) (fun z : Fin 1 → A => h (z 0)) X ω - ∫ a, h a ∂ν))
      atTop Z (fun _ => μ) μ' := by
  let S (i : ℕ) := h ∘ X i
  have hp : MeasurePreserving (X 0) μ ν := ⟨hX 0, hd 0⟩
  have hv : IdentDistrib (S 0) h μ ν :=
    ⟨(hm.comp (hX 0)).aemeasurable, hm.aemeasurable, by rw [← Measure.map_map hm (hX 0), hd 0]⟩
  have hZ' : HasLaw Z (gaussianReal 0 (Var[S 0; μ]).toNNReal) μ' := by rwa [hv.variance_eq]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ' (hh.comp_measurePreserving hp)
    (hi.comp (fun _ => h) (fun _ => hm)) (fun i =>
      (show IdentDistrib (X i) (X 0) μ μ from
        ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hd i).trans (hd 0).symm⟩).comp hm)
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  have hmean := integral_comp_measurePreserving hp hm.aestronglyMeasurable
  change (Real.sqrt n)⁻¹ * ((∑ j ∈ Finset.range n, h (X j ω)) - n * ∫ ω, h (X 0 ω) ∂μ) = _
  rw [hmean]
  change _ = Real.sqrt n * (statistic (n := n) (fun z : Fin 1 → A => h (z 0)) X ω - _)
  rw [statistic_orderOne]
  by_cases hn : n = 0
  · simp [hn]
  · have hs : Real.sqrt n ≠ 0 := by positivity
    have hSq := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [← hSq]
    field_simp
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]

end Econometrics.Statistics.UStatistics





















