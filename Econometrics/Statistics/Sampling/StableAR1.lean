module

public import Econometrics.Statistics.Sampling.FiniteLinearFilter
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! # Stable scalar autoregression

The construction takes place in a complete real inner product space, including real L².
For centered white noise it is a causal covariance-stationary solution.
-/

@[expose] public section

open scoped Topology RealInnerProductSpace
open Filter

namespace Econometrics.Statistics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Causal infinite moving-average representation of the AR(1) solution. -/
noncomputable def stableAR1 (φ : ℝ) (innovation : ℤ → H) (t : ℤ) : H :=
  ∑' k : ℕ, φ ^ k • innovation (t - k)

variable {φ variance : ℝ} {innovation : ℤ → H}

omit [CompleteSpace H] in
private theorem innovation_norm_eq (noise : OrthogonalWhiteNoise innovation variance) (t : ℤ) :
    ‖innovation t‖ = ‖innovation 0‖ := by
  have sq (s : ℤ) : ‖innovation s‖ ^ 2 = variance := by
    rw [← real_inner_self_eq_norm_sq, noise.inner_eq, ite_eq_left rfl]
  nlinarith [sq t, sq 0, norm_nonneg (innovation t), norm_nonneg (innovation 0)]

theorem summable_stableAR1 (stable : ‖φ‖ < 1) (noise : OrthogonalWhiteNoise innovation variance)
    (t : ℤ) :
    Summable fun k : ℕ => φ ^ k • innovation (t - k) := by
  apply Summable.of_norm
  simpa only [norm_smul, norm_pow, innovation_norm_eq noise] using
    (summable_geometric_of_norm_lt_one (show ‖‖φ‖‖ < 1 by simpa using stable)).mul_right
      ‖innovation 0‖

/-- Orthogonality to the constant vector, i.e. centering in L², passes to the causal solution. -/
theorem inner_stableAR1_eq_zero_of_centered (stable : ‖φ‖ < 1)
    (noise : OrthogonalWhiteNoise innovation variance)
    (constant : H) (centered : ∀ t, ⟪constant, innovation t⟫ = 0) (t : ℤ) :
    ⟪constant, stableAR1 φ innovation t⟫ = 0 := by
  change (innerSL ℝ constant) (∑' k : ℕ, φ ^ k • innovation (t - k)) = _
  rw [(innerSL ℝ constant).map_tsum (summable_stableAR1 stable noise t)]
  simp [innerSL_apply_apply, centered]

theorem stableAR1_recursion (stable : ‖φ‖ < 1) (noise : OrthogonalWhiteNoise innovation variance)
    (t : ℤ) :
    stableAR1 φ innovation t = φ • stableAR1 φ innovation (t - 1) + innovation t := by
  unfold stableAR1
  rw [(summable_stableAR1 stable noise t).tsum_eq_zero_add, add_comm]
  simp only [Nat.cast_zero, sub_zero, pow_zero, one_smul]
  congr 1
  rw [← (summable_stableAR1 stable noise (t - 1)).tsum_const_smul]
  exact tsum_congr fun k => by
    rw [pow_succ', mul_smul, show t - ((k + 1 : ℕ) : ℤ) = t - 1 - k by omega]

/-- Cross-covariance with a dated innovation picks out its causal coefficient. -/
theorem inner_innovation_stableAR1 (stable : ‖φ‖ < 1)
    (noise : OrthogonalWhiteNoise innovation variance) (s t : ℤ) :
    ⟪innovation s, stableAR1 φ innovation t⟫ =
      if s ≤ t then φ ^ (t - s).toNat * variance else 0 := by
  unfold stableAR1
  change (innerSL ℝ (innovation s)) (∑' k : ℕ, φ ^ k • innovation (t - k)) = _
  rw [(innerSL ℝ (innovation s)).map_tsum (summable_stableAR1 stable noise t)]
  simp only [innerSL_apply_apply, real_inner_smul_right, noise.inner_eq]
  split_ifs with hst
  · rw [tsum_eq_single (t - s).toNat]
    · rw [ite_eq_left (by omega : s = t - ((t - s).toNat : ℤ))]
    · intro k hk
      rw [ite_eq_right (by omega : s ≠ t - (k : ℤ)), mul_zero]
  · have hz (k : ℕ) : (if s = t - (k : ℤ) then variance else 0) = 0 :=
      ite_eq_right (by omega)
    simp_rw [hz, mul_zero, tsum_zero]

theorem stableAR1_variance (stable : ‖φ‖ < 1) (noise : OrthogonalWhiteNoise innovation variance)
    (t : ℤ) :
    ⟪stableAR1 φ innovation t, stableAR1 φ innovation t⟫ = variance / (1 - φ ^ 2) := by
  conv_lhs => rhs; unfold stableAR1
  change (innerSL ℝ (stableAR1 φ innovation t)) (∑' k : ℕ, φ ^ k • innovation (t - k)) = _
  rw [(innerSL ℝ (stableAR1 φ innovation t)).map_tsum (summable_stableAR1 stable noise t)]
  calc
    _ = ∑' k : ℕ, (φ ^ 2) ^ k * variance := by
      congr 1
      ext k
      rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm,
        inner_innovation_stableAR1 stable noise, ite_eq_left (by omega : t - (k : ℤ) ≤ t),
        show (t - (t - (k : ℤ))).toNat = k by omega, pow_right_comm, pow_two]
      ring
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one]
      · ring
      · rw [norm_pow, pow_two]
        nlinarith [norm_nonneg φ]

theorem stableAR1_covariance (stable : ‖φ‖ < 1)
    (noise : OrthogonalWhiteNoise innovation variance) (t : ℤ) (h : ℕ) :
    ⟪stableAR1 φ innovation t, stableAR1 φ innovation (t + h)⟫ =
      φ ^ h * (variance / (1 - φ ^ 2)) := by
  induction h with
  | zero => simpa using stableAR1_variance stable noise t
  | succ h ih =>
      rw [stableAR1_recursion stable noise (t + ((h + 1 : ℕ) : ℤ)), inner_add_right,
        real_inner_smul_right, real_inner_comm (innovation (t + ((h + 1 : ℕ) : ℤ))),
        inner_innovation_stableAR1 stable noise, ite_eq_right (by omega : ¬ t + ((h + 1 : ℕ) : ℤ) ≤ t),
        add_zero, show t + ((h + 1 : ℕ) : ℤ) - 1 = t + h by omega, ih, pow_succ']
      ring

/-- The autocovariance depends on the absolute value of a signed lag. -/
theorem stableAR1_covariance_signed (stable : ‖φ‖ < 1)
    (noise : OrthogonalWhiteNoise innovation variance) (t h : ℤ) :
    ⟪stableAR1 φ innovation t, stableAR1 φ innovation (t + h)⟫ =
      φ ^ h.natAbs * (variance / (1 - φ ^ 2)) := by
  by_cases hn : 0 ≤ h
  · simpa only [Int.natAbs_of_nonneg hn] using stableAR1_covariance stable noise t h.natAbs
  · have heq : t + h + (h.natAbs : ℤ) = t := by
      rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)]
      omega
    rw [real_inner_comm (stableAR1 φ innovation (t + h))]
    simpa only [heq] using stableAR1_covariance stable noise (t + h) h.natAbs

/-- Uniqueness among solutions with a uniform bound in L² norm. -/
theorem stableAR1_unique (stable : ‖φ‖ < 1) (noise : OrthogonalWhiteNoise innovation variance)
    (solution : ℤ → H)
    (recursion : ∀ t, solution t = φ • solution (t - 1) + innovation t)
    (C : ℝ) (bound : ∀ t, ‖solution t‖ ≤ C) :
    solution = stableAR1 φ innovation := by
  let error (t : ℤ) := solution t - stableAR1 φ innovation t
  have errorRec (t : ℤ) : error t = φ • error (t - 1) := by
    dsimp [error]
    rw [recursion t, stableAR1_recursion stable noise t, add_sub_add_right_eq_sub, smul_sub]
  have iterate (t : ℤ) (n : ℕ) : error t = φ ^ n • error (t - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          error t = φ ^ n • error (t - n) := ih
          _ = φ ^ (n + 1) • error (t - (n + 1 : ℕ)) := by
            rw [errorRec (t - n), smul_smul, pow_succ]
            rw [show t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) by omega]
  have boundStable (t : ℤ) : ‖stableAR1 φ innovation t‖ = ‖stableAR1 φ innovation 0‖ := by
    have sq (s : ℤ) := (real_inner_self_eq_norm_sq (stableAR1 φ innovation s)).symm.trans
      (stableAR1_variance stable noise s)
    nlinarith [sq t, sq 0, norm_nonneg (stableAR1 φ innovation t),
      norm_nonneg (stableAR1 φ innovation 0)]
  ext t
  apply sub_eq_zero.mp
  change error t = 0
  apply norm_eq_zero.mp
  have upper (n : ℕ) : ‖error t‖ ≤ ‖φ‖ ^ n * (C + ‖stableAR1 φ innovation 0‖) := by
    rw [iterate t n, norm_smul, norm_pow]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (bound _) (boundStable _).le)
  have lim : Tendsto (fun n : ℕ => ‖φ‖ ^ n * (C + ‖stableAR1 φ innovation 0‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg φ) stable).mul_const
      (C + ‖stableAR1 φ innovation 0‖)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds lim upper) (norm_nonneg _)

end Econometrics.Statistics
