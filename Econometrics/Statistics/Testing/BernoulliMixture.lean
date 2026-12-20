module

public import Econometrics.Statistics.Testing.SequentialInversion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

/-! # Finite Bernoulli likelihood-ratio mixtures -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ProbabilityTheory ENNReal NNReal

namespace Econometrics.Statistics.Sequential

variable {Ω J : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}

/-- The support-restricted likelihood ratio when an outcome is coded as zero or one.
At a null endpoint the impossible observation contributes zero. -/
noncomputable def bernoulliFactor (p q x : ℝ) : ℝ :=
  (1 - x) * ((1 - q) / (1 - p)) + x * (q / p)

@[simp] theorem bernoulliFactor_zero (p q : ℝ) :
    bernoulliFactor p q 0 = (1 - q) / (1 - p) := by simp [bernoulliFactor]

@[simp] theorem bernoulliFactor_one (p q : ℝ) :
    bernoulliFactor p q 1 = q / p := by simp [bernoulliFactor]

theorem bernoulliFactor_expected_interior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (q : ℝ) : bernoulliFactor p q p = 1 := by
  unfold bernoulliFactor
  field_simp
  ring

theorem bernoulliFactor_expected_le_one {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : bernoulliFactor p q p ≤ 1 := by
  rcases hp.1.eq_or_lt with h | h
  · simp [← h, hq.1]
  rcases hp.2.eq_or_lt with h' | h'
  · simpa [h'] using hq.2
  rw [bernoulliFactor_expected_interior h h']

theorem bernoulliFactor_nonneg {p q x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernoulliFactor p q x := by
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2)
    (div_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hp.2)))
    (mul_nonneg hx.1 (div_nonneg hq.1 hp.1))

/-- The product after observing the first `n` binary outcomes. -/
noncomputable def bernoulliRatio (p q : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n, bernoulliFactor p q (X k ω)

theorem bernoulliRatio_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hbinary : ∀ k ω, X k ω = 0 ∨ X k ω = 1) (n : ℕ) (ω : Ω) :
    0 ≤ bernoulliRatio p q X n ω := by
  apply Finset.prod_nonneg
  intro k _
  apply bernoulliFactor_nonneg hp hq
  rcases hbinary k ω with h | h <;> rw [h] <;> norm_num

/-- A conditional Bernoulli law supplies the binary support and the conditional mean.
The likelihood ratio is a supermartingale, including both degenerate nulls. -/
theorem bernoulliRatio_supermartingale [IsProbabilityMeasure μ] {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hbinary : ∀ k ω, X k ω = 0 ∨ X k ω = 1)
    (hlaw : ∀ k, μ[X k | ℱ k] =ᵐ[μ] fun _ => p) :
    Supermartingale (bernoulliRatio p q X) ℱ μ := by
  let a := (1 - q) / (1 - p)
  let b := q / p
  let C := |a| + |b|
  let L := bernoulliRatio p q X
  have haff (k : ℕ) : (fun ω => bernoulliFactor p q (X k ω)) =
      (fun _ => a) + (b - a) • X k := by
    ext ω
    simp only [bernoulliFactor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    ring
  have hA (k : ℕ) : StronglyMeasurable[ℱ (k + 1)]
      (fun ω => bernoulliFactor p q (X k ω)) := by
    rw [haff]
    exact stronglyMeasurable_const.add ((hX k).const_smul _)
  have hAD : StronglyAdapted ℱ L := by
    intro n
    exact Finset.stronglyMeasurable_fun_prod _ fun k hk =>
      (hA k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hI (n : ℕ) : Integrable (L n) μ := by
    refine (integrable_const (C ^ n)).mono' ((hAD n).mono (ℱ.le n)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      change ‖∏ k ∈ Finset.range n, bernoulliFactor p q (X k ω)‖ ≤ C ^ n
      calc
        _ = ∏ k ∈ Finset.range n, ‖bernoulliFactor p q (X k ω)‖ := norm_prod _ _
        _ ≤ ∏ _k ∈ Finset.range n, C := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
          rcases hbinary k ω with h | h
          · rw [h, bernoulliFactor_zero, Real.norm_eq_abs]
            exact le_add_of_nonneg_right (abs_nonneg b)
          · rw [h, bernoulliFactor_one, Real.norm_eq_abs]
            exact le_add_of_nonneg_left (abs_nonneg a)
        _ = _ := by simp
  have hXI (k : ℕ) : Integrable (X k) μ := by
    refine (integrable_const (1 : ℝ)).mono' ((hX k).mono (ℱ.le (k + 1))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rcases hbinary k ω with h | h <;> simp [h]
  refine supermartingale_nat hAD hI fun k => ?_
  let W (ω : Ω) := bernoulliFactor p q (X k ω)
  have hWI : Integrable W μ := by
    change Integrable (fun ω => bernoulliFactor p q (X k ω)) μ
    rw [haff]
    exact (integrable_const a).add ((hXI k).smul (b - a))
  have hstep : L (k + 1) = L k * W := by
    ext ω
    simp [L, W, bernoulliRatio, Finset.prod_range_succ]
  have hcond : μ[W | ℱ k] =ᵐ[μ] fun _ => bernoulliFactor p q p := by
    change μ[(fun ω => bernoulliFactor p q (X k ω)) | ℱ k] =ᵐ[μ] _
    rw [haff]
    refine (condExp_add (integrable_const a) ((hXI k).smul (b - a)) (ℱ k)).trans ?_
    rw [condExp_const (ℱ.le k)]
    filter_upwards [condExp_smul (b - a) (X k) (ℱ k), hlaw k] with ω hω hμ
    simp only [Pi.add_apply, hω, Pi.smul_apply, hμ, smul_eq_mul, a, b]
    unfold bernoulliFactor
    ring
  change μ[L (k + 1) | ℱ k] ≤ᵐ[μ] L k
  rw [hstep]
  have hprod : Integrable (L k * W) μ := by rw [← hstep]; exact hI (k + 1)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hAD k) hprod hWI, hcond] with ω hω hc
  rw [hω, Pi.mul_apply, hc]
  exact mul_le_of_le_one_right (bernoulliRatio_nonneg hp hq hbinary k ω)
    (bernoulliFactor_expected_le_one hp hq)

variable [Fintype J]

/-- A finite mixture with prespecified weights and alternative success probabilities. -/
noncomputable def bernoulliMixture (weights q : J → ℝ) (p : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j, weights j * bernoulliRatio p (q j) X n ω

theorem bernoulliMixture_nonneg {weights q : J → ℝ} (hw : ∀ j, 0 ≤ weights j)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    {X : ℕ → Ω → ℝ} (hbinary : ∀ k ω, X k ω = 0 ∨ X k ω = 1) (n : ℕ) (ω : Ω) :
    0 ≤ bernoulliMixture weights q p X n ω :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (bernoulliRatio_nonneg hp (hq j) hbinary n ω)

theorem bernoulliMixture_supermartingale [IsProbabilityMeasure μ] {weights q : J → ℝ}
    (hw : ∀ j, 0 ≤ weights j) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hbinary : ∀ k ω, X k ω = 0 ∨ X k ω = 1)
    (hlaw : ∀ k, μ[X k | ℱ k] =ᵐ[μ] fun _ => p) :
    Supermartingale (bernoulliMixture weights q p X) ℱ μ := by
  let Z (j : J) := weights j • bernoulliRatio p (q j) X
  have hZ (j : J) : Supermartingale (Z j) ℱ μ :=
    (bernoulliRatio_supermartingale hp (hq j) hX hbinary hlaw).smul_nonneg (hw j)
  have had : StronglyAdapted ℱ (bernoulliMixture weights q p X) := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hZ j).stronglyAdapted n
  have hi (n : ℕ) : Integrable (bernoulliMixture weights q p X n) μ :=
    integrable_finsetSum _ fun j _ => (hZ j).integrable n
  refine supermartingale_nat had hi fun n => ?_
  have heq (k : ℕ) : bernoulliMixture weights q p X k = ∑ j, Z j k := by
    ext ω
    simp [bernoulliMixture, Z, Finset.sum_apply]
  rw [heq (n + 1), heq n]
  refine (condExp_finsetSum (fun j _ => (hZ j).integrable (n + 1)) (ℱ n)).le.trans ?_
  filter_upwards [eventually_all.mpr fun j : J => (hZ j).2.1 n (n + 1) n.le_succ] with ω hω
  simpa only [Finset.sum_apply] using Finset.sum_le_sum (fun j _ => hω j)

/-- The Bernoulli confidence sequence inherits the simultaneous bound from mixture inversion. -/
theorem bernoulliMixture_miscoverage_le [IsProbabilityMeasure μ] {weights q : J → ℝ}
    (hw : ∀ j, 0 ≤ weights j) (hsum : ∑ j, weights j = 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hbinary : ∀ k ω, X k ω = 0 ∨ X k ω = 1)
    (hlaw : ∀ k, μ[X k | ℱ k] =ᵐ[μ] fun _ => p) {b : ℝ≥0} (hb : b ≠ 0) :
    μ {ω | ∃ n, p ∉ confidenceSet (fun p => bernoulliMixture weights q p X) b n ω} ≤
      (b : ℝ≥0∞)⁻¹ := by
  refine simultaneous_miscoverage_le _ p
    (bernoulliMixture_supermartingale hw hp hq hX hbinary hlaw)
    (bernoulliMixture_nonneg hw hp hq hbinary) ?_ hb
  simp [bernoulliMixture, bernoulliRatio, hsum]

/-- The parameter is restricted to the Bernoulli parameter space. An endpoint is also
discarded once the data contain an outcome impossible at that endpoint. -/
def bernoulliConfidenceSet (weights q : J → ℝ) (X : ℕ → Ω → ℝ) (b : ℝ)
    (n : ℕ) (ω : Ω) : Set ℝ :=
  {p | p ∈ Set.Icc 0 1 ∧ (p = 0 → ∀ k < n, X k ω = 0) ∧
    (p = 1 → ∀ k < n, X k ω = 1) ∧
    p ∈ confidenceSet (fun p => bernoulliMixture weights q p X) b n ω}

/-- Removing the impossible endpoints preserves the simultaneous confidence bound. -/
theorem bernoulliConfidenceSet_miscoverage_le [IsProbabilityMeasure μ] {weights q : J → ℝ}
    (hw : ∀ j, 0 ≤ weights j) (hsum : ∑ j, weights j = 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hbinary : ∀ k ω, X k ω = 0 ∨ X k ω = 1)
    (hlaw : ∀ k, μ[X k | ℱ k] =ᵐ[μ] fun _ => p) {b : ℝ≥0} (hb : b ≠ 0) :
    μ {ω | ∃ n, p ∉ bernoulliConfidenceSet weights q X b n ω} ≤ (b : ℝ≥0∞)⁻¹ := by
  have hI (k : ℕ) : Integrable (X k) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hX k).mono (ℱ.le (k + 1))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rcases hbinary k ω with h | h <;> simp [h]
  have hMean (k : ℕ) : (∫ ω, X k ω ∂μ) = p := by
    rw [← integral_condExp (ℱ.le k) (f := X k)]
    simpa using integral_congr_ae (hlaw k)
  have hzero (h : p = 0) (k : ℕ) : ∀ᵐ ω ∂μ, X k ω = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun ω => ?_) (hI k)).mp (by rw [hMean, h])
    rcases hbinary k ω with hk | hk <;> simp [hk]
  have hone (h : p = 1) (k : ℕ) : ∀ᵐ ω ∂μ, X k ω = 1 := by
    let Y : Ω → ℝ := (fun _ => (1 : ℝ)) - X k
    have hi : Integrable Y μ := (integrable_const _).sub (hI k)
    have hN : 0 ≤ Y := fun ω => by
      rcases hbinary k ω with hk | hk <;> simp [Y, hk]
    have hM : (∫ ω, Y ω ∂μ) = 0 := by
      rw [show Y = (fun _ => (1 : ℝ)) - X k from rfl,
        integral_sub' (integrable_const _) (hI k), integral_const, probReal_univ,
        one_smul, hMean, h, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg hN hi).mp hM] with ω hω
    exact (sub_eq_zero.mp hω).symm
  have hcompat : ∀ᵐ ω ∂μ, (p = 0 → ∀ k, X k ω = 0) ∧ (p = 1 → ∀ k, X k ω = 1) := by
    have h0 : ∀ᵐ ω ∂μ, p = 0 → ∀ k, X k ω = 0 := by
      by_cases hp0 : p = 0
      · simpa [hp0] using (ae_all_iff.mpr (hzero hp0))
      · simp [hp0]
    have h1 : ∀ᵐ ω ∂μ, p = 1 → ∀ k, X k ω = 1 := by
      by_cases hp1 : p = 1
      · simpa [hp1] using (ae_all_iff.mpr (hone hp1))
      · simp [hp1]
    exact h0.and h1
  refine (measure_mono_ae ?_).trans (bernoulliMixture_miscoverage_le hw hsum hp hq hX hbinary hlaw hb)
  filter_upwards [hcompat] with ω hω hbad
  obtain ⟨n, hn⟩ := hbad
  exact ⟨n, fun h => hn ⟨hp, fun h0 k _ => hω.1 h0 k, fun h1 k _ => hω.2 h1 k, h⟩⟩

end Econometrics.Statistics.Sequential
