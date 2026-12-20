module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # Moment bounds for sums of independent centered random variables -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory ENNReal

namespace Econometrics.Statistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integral_pow_le_four {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (k : ℕ) (hk : k ≤ 4) : Integrable (fun ω => X ω ^ k) μ := by
  have hp : MemLp X (k : ℝ≥0∞) μ :=
    hX.mono_exponent (by exact_mod_cast hk)
  exact hp.integrable_norm_pow'.mono' (hX.aestronglyMeasurable.pow k)
    (Eventually.of_forall fun ω => by rw [norm_pow])

omit [IsProbabilityMeasure μ] in
theorem lpNorm_two_eq_sqrt_second_moment {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    lpNorm X 2 μ = Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hX, Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, sq_abs, Real.rpow_natCast_mul]

omit [IsProbabilityMeasure μ] in
theorem lpNorm_four_pow_eq_fourth_moment {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    (lpNorm X 4 μ)^4 = ∫ ω, X ω ^ 4 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hX]
  have hAbs (x : ℝ) : ‖x‖ ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp_rw [ENNReal.toReal_ofNat, hAbs]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun ω => by positivity)]
  norm_num

/-- A sum of independent centered terms with uniformly bounded second and fourth
moments has a fourth moment bounded by a constant times the square of its length. -/
theorem independent_sum_fourth_moment_bound (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 4 μ) (hMean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {M₂ M₄ : ℝ} (hM₂ : 0 ≤ M₂) (hM₄ : 0 ≤ M₄)
    (h₂ : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ M₂)
    (h₄ : ∀ i, (∫ ω, X i ω ^ 4 ∂μ) ≤ M₄) (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 2 ∂μ) ≤ (n : ℝ) * M₂ ∧
    (∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 4 ∂μ) ≤ (n : ℝ)^2 * (M₄ + 3 * M₂^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := ∑ i ∈ Finset.range n, X i
    let Y := X n
    have hS : MemLp S 4 μ := memLp_finsetSum' (Finset.range n) fun i _ => hLp i
    have hY := hLp n
    have hInd : IndepFun S Y μ :=
      hIndep.indepFun_finsetSum_of_notMem₀ (fun i => (hLp i).aemeasurable)
        (by simp : n ∉ Finset.range n)
    have hMeanS : (∫ ω, S ω ∂μ) = 0 := by
      simp only [S, Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (hLp i).integrable (by norm_num)]
      simp [hMean]
    have hMeanY : (∫ ω, Y ω ∂μ) = 0 := hMean n
    have hfactors (a b : ℕ) :
        (∫ ω, S ω ^ a * Y ω ^ b ∂μ) =
          (∫ ω, S ω ^ a ∂μ) * ∫ ω, Y ω ^ b ∂μ := by
      have hh := hInd.comp (φ := fun x : ℝ => x ^ a) (ψ := fun x : ℝ => x ^ b)
        (by fun_prop) (by fun_prop)
      exact hh.integral_mul_eq_mul_integral (hS.aestronglyMeasurable.pow _) (hY.aestronglyMeasurable.pow _)
    have iprod (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
        Integrable (fun ω => S ω ^ a * Y ω ^ b) μ := by
      exact ((hInd.comp (φ := fun x : ℝ => x ^ a) (ψ := fun x : ℝ => x ^ b)
        (by fun_prop) (by fun_prop)).integrable_mul
          (integral_pow_le_four hS a ha) (integral_pow_le_four hY b hb))
    have hSq :
        (∫ ω, (S ω + Y ω)^2 ∂μ) = (∫ ω, S ω^2 ∂μ) + ∫ ω, Y ω^2 ∂μ := by
      let P (ω : Ω) := S ω ^ 2
      let Q (ω : Ω) := 2 * (S ω ^ 1 * Y ω ^ 1)
      let R (ω : Ω) := Y ω ^ 2
      have ip : Integrable P μ := integral_pow_le_four hS 2 (by decide)
      have iq : Integrable Q μ := (iprod 1 1 (by decide) (by decide)).const_mul 2
      have ir : Integrable R μ := integral_pow_le_four hY 2 (by decide)
      calc
        _ = ∫ ω, (P + Q + R) ω ∂μ := integral_congr_ae (Eventually.of_forall fun ω => by
          simp only [P, Q, R, Pi.add_apply, pow_one]; ring)
        _ = _ := by
          rw [integral_add' (ip.add iq) ir, integral_add' ip iq]
          simp only [P, Q, R, integral_const_mul, hfactors]
          simp only [pow_one, hMeanS, zero_mul, mul_zero, add_zero]
    let Q₁ (ω : Ω) := S ω ^ 4
    let Q₂ (ω : Ω) := 4 * (S ω ^ 3 * Y ω ^ 1)
    let Q₃ (ω : Ω) := 6 * (S ω ^ 2 * Y ω ^ 2)
    let Q₄ (ω : Ω) := 4 * (S ω ^ 1 * Y ω ^ 3)
    let Q₅ (ω : Ω) := Y ω ^ 4
    have i₁ : Integrable Q₁ μ := integral_pow_le_four hS 4 le_rfl
    have i₂ : Integrable Q₂ μ := (iprod 3 1 (by decide) (by decide)).const_mul 4
    have i₃ : Integrable Q₃ μ := (iprod 2 2 (by decide) (by decide)).const_mul 6
    have i₄ : Integrable Q₄ μ := (iprod 1 3 (by decide) (by decide)).const_mul 4
    have i₅ : Integrable Q₅ μ := integral_pow_le_four hY 4 le_rfl
    have hFourth :
        (∫ ω, (S ω + Y ω)^4 ∂μ) =
          (∫ ω, S ω^4 ∂μ) + 6 * (∫ ω, S ω^2 ∂μ) * (∫ ω, Y ω^2 ∂μ) +
            ∫ ω, Y ω^4 ∂μ := by
      calc
        _ = ∫ ω, (Q₁ + Q₂ + Q₃ + Q₄ + Q₅) ω ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun ω => by
            simp only [Q₁, Q₂, Q₃, Q₄, Q₅, Pi.add_apply, pow_one]
            ring
        _ = _ := by
          rw [integral_add' (((i₁.add i₂).add i₃).add i₄) i₅,
            integral_add' ((i₁.add i₂).add i₃) i₄,
            integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂]
          dsimp [Q₁, Q₂, Q₃, Q₄, Q₅]
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            hfactors, hfactors, hfactors]
          simp only [pow_one, hMeanS, hMeanY, mul_zero, zero_mul, add_zero]
          ring
    have hS₂ : (∫ ω, S ω^2 ∂μ) ≤ (n : ℝ) * M₂ := by
      simpa only [S, Finset.sum_apply] using ih.1
    have hS₄ : (∫ ω, S ω^4 ∂μ) ≤ (n : ℝ)^2 * (M₄ + 3 * M₂^2) := by
      simpa only [S, Finset.sum_apply] using ih.2
    have hY₂ : (∫ ω, Y ω^2 ∂μ) ≤ M₂ := h₂ n
    have hY₄ : (∫ ω, Y ω^4 ∂μ) ≤ M₄ := h₄ n
    have hcross := mul_le_mul hS₂ hY₂
      (integral_nonneg fun ω => sq_nonneg (Y ω)) (by positivity : 0 ≤ (n : ℝ) * M₂)
    simp_rw [Finset.sum_range_succ]
    have hNext (ω : Ω) : (∑ i ∈ Finset.range n, X i ω) + X n ω = S ω + Y ω := by
      simp only [S, Y, Finset.sum_apply]
    simp_rw [hNext]
    rw [hSq, hFourth, Nat.cast_succ]
    constructor
    · linarith [hS₂, hY₂]
    · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith [hS₄, hcross, hY₄, mul_nonneg hn hM₄, sq_nonneg M₂]

/-- A convenient fourth-norm bound for a normalized independent centered sum. -/
theorem lpNorm_four_independent_average_le (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 4 μ) (hMean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {M₂ M₄ : ℝ} (hM₂ : 0 ≤ M₂) (hM₄ : 0 ≤ M₄)
    (h₂ : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ M₂)
    (h₄ : ∀ i, (∫ ω, X i ω ^ 4 ∂μ) ≤ M₄) {n : ℕ} (hn : 0 < n) :
    lpNorm (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) 4 μ ≤
      (1 + M₄ + 3 * M₂^2) / Real.sqrt n := by
  let K := 1 + M₄ + 3 * M₂^2
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [sq_nonneg M₂]
  have hs : AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range n, X i ω) μ :=
    (memLp_finsetSum (Finset.range n) (fun i _ => hLp i)).aestronglyMeasurable
  have hsum := (independent_sum_fourth_moment_bound X hIndep hLp hMean hM₂ hM₄ h₂ h₄ n).2
  have hR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRoot := Real.sq_sqrt hR.le
  have hsumNorm : lpNorm (fun ω => ∑ i ∈ Finset.range n, X i ω) 4 μ ≤
      Real.sqrt n * K := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide)
      (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hK))
    rw [lpNorm_four_pow_eq_fourth_moment hs, mul_pow,
      show (Real.sqrt (n : ℝ))^4 = (n : ℝ)^2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hRoot]]
    apply hsum.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hK2 : K ≤ K ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (zero_le_one.trans hK)]
    have hK4 : K ^ 2 ≤ K ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (sq_nonneg K)]
    exact (show M₄ + 3 * M₂^2 ≤ K by dsimp [K]; linarith).trans (hK2.trans hK4)
  rw [lpNorm_fun_div_natCast hn.ne']
  apply (div_le_div_of_nonneg_right hsumNorm hR.le).trans
  rw [div_le_div_iff₀ hR (Real.sqrt_pos.2 hR)]
  change Real.sqrt n * K * Real.sqrt n ≤ K * n
  rw [show Real.sqrt (n : ℝ) * K * Real.sqrt n = K * (Real.sqrt n)^2 by ring, hRoot]

omit [IsProbabilityMeasure μ] in
/-- For a sum whose cross moments vanish off uniformly bounded neighborhoods, the
second moment grows at most linearly in the number of summands. -/
theorem second_moment_sum_le_of_support {ι : Type*} [DecidableEq ι]
    (Y : ι → Ω → ℝ) (s : Finset ι) (neighbors : ι → Finset ι) (D : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hLp : ∀ i ∈ s, MemLp (Y i) 2 μ)
    (hcard : ∀ i ∈ s, (neighbors i).card ≤ D)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, j ∉ neighbors i → (∫ ω, Y i ω * Y j ω ∂μ) = 0)
    (hdiag : ∀ i ∈ s, (∫ ω, Y i ω ^ 2 ∂μ) ≤ M) :
    (∫ ω, (∑ i ∈ s, Y i ω)^2 ∂μ) ≤ (s.card : ℝ) * D * M := by
  have hInt (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω => Y i ω * Y j ω) μ := (hLp i hi).integrable_mul (hLp j hj)
  have hInt' (i : ι) (hi : i ∈ s) : Integrable (fun ω => ∑ j ∈ s, Y i ω * Y j ω) μ :=
    integrable_finsetSum _ fun j hj => hInt i hi j hj
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ hInt']
  calc
    _ ≤ ∑ _ ∈ s, (D : ℝ) * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [integral_finsetSum _ (hInt i hi)]
      rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := s) (s₂ := neighbors i))
        (fun j hj hj' => hcross i hi j hj fun hm => hj' (Finset.mem_inter.mpr ⟨hj, hm⟩))]
      calc
        _ ≤ ∑ _ ∈ s ∩ neighbors i, M := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := (Finset.mem_inter.mp hj).1
          have hmono := integral_mono (hInt i hi j hj')
            (((hLp i hi).integrable_sq.add (hLp j hj').integrable_sq).div_const (2 : ℝ))
            (fun ω => by dsimp; nlinarith [sq_nonneg (Y i ω - Y j ω)])
          simp only [Pi.add_apply] at hmono
          rw [integral_div] at hmono
          rw [integral_add (hLp i hi).integrable_sq (hLp j hj').integrable_sq] at hmono
          linarith [hdiag i hi, hdiag j hj']
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            ((Finset.card_le_card Finset.inter_subset_right).trans (hcard i hi))) hM
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Econometrics.Statistics
