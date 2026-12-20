module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Scalar linear and Gaussian innovation updates. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Econometrics.Statistics.ScalarKalman

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X Y : Ω → ℝ}

/-- The scalar projection gain. -/
noncomputable def gain (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  cov[X, Y; P] / Var[Y; P]

/-- Affine update at the observed innovation. -/
noncomputable def estimate (P : Measure Ω) (X Y : Ω → ℝ) (y : ℝ) : ℝ :=
  P[X] + gain P X Y * (y - P[Y])

/-- The scalar Schur-complement covariance. -/
noncomputable def updatedVariance (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  Var[X; P] - cov[X, Y; P] ^ 2 / Var[Y; P]

theorem residual_orthogonal (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hv : Var[Y; P] ≠ 0) :
    cov[fun ω ↦ X ω - gain P X Y * Y ω, Y; P] = 0 := by
  have hscaled : MemLp (fun ω ↦ gain P X Y * Y ω) 2 P := hY.const_mul _
  rw [covariance_fun_sub_left hX hscaled hY, covariance_const_mul_left,
    covariance_self hY.aemeasurable, gain]
  field_simp <;> ring

theorem residual_variance (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hv : Var[Y; P] ≠ 0) :
    Var[fun ω ↦ X ω - gain P X Y * Y ω; P] = updatedVariance P X Y := by
  have hscaled : MemLp (fun ω ↦ gain P X Y * Y ω) 2 P := hY.const_mul _
  rw [show (fun ω ↦ X ω - gain P X Y * Y ω) =
      X - (fun ω ↦ gain P X Y * Y ω) from rfl,
    variance_sub hX hscaled, variance_const_mul, covariance_const_mul_right, gain,
    updatedVariance]
  field_simp <;> ring

/-- Exact loss decomposition among affine predictors, parameterized by the
predicted mean and the slope on the centered observation. -/
theorem affine_risk_decomposition (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hv : Var[Y; P] ≠ 0) (a b : ℝ) :
    (∫ ω, (X ω - (a + b * (Y ω - P[Y]))) ^ 2 ∂P) =
      updatedVariance P X Y + (b - gain P X Y) ^ 2 * Var[Y; P] + (a - P[X]) ^ 2 := by
  let B := fun ω ↦ b * Y ω
  let R := fun ω ↦ X ω - B ω
  have hB : MemLp B 2 P := hY.const_mul b
  have hR : MemLp R 2 P := hX.sub hB
  have he : (fun ω ↦ X ω - (a + b * (Y ω - P[Y]))) =
      (fun ω ↦ R ω + (b * P[Y] - a)) := by
    funext ω
    simp only [R, B]
    ring
  have hm : P[R] = P[X] - b * P[Y] := by
    have hBb : Integrable B P := hB.integrable (by norm_num)
    unfold R
    rw [integral_sub (hX.integrable (by norm_num)) hBb]
    simp [B, integral_const_mul]
  have hvar : Var[R; P] = Var[X; P] + b ^ 2 * Var[Y; P] - 2 * b * cov[X, Y; P] := by
    unfold R B
    rw [show (fun ω ↦ X ω - b * Y ω) = X - (fun ω ↦ b * Y ω) from rfl,
      variance_sub hX hB, variance_const_mul, covariance_const_mul_right]
    ring
  have hnorm : (∫ ω, (R ω + (b * P[Y] - a)) ^ 2 ∂P) =
      Var[R; P] + (P[R] + (b * P[Y] - a)) ^ 2 := by
    let C := b * P[Y] - a
    have hRC : MemLp (fun ω ↦ R ω + C) 2 P := hR.add (memLp_const C)
    have hv' := variance_eq_sub hRC
    rw [variance_add_const hR.aestronglyMeasurable,
      integral_add (hR.integrable (by norm_num)) (integrable_const C)] at hv'
    simpa [C] using (eq_add_of_sub_eq (Eq.symm hv'))
  rw [congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ^ 2 ∂P) he, hnorm, hm, hvar,
    updatedVariance, gain]
  field_simp <;> ring

/-- The covariance gain and prior mean minimize mean squared error. -/
theorem estimate_minimizes (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hv : Var[Y; P] ≠ 0) (a b : ℝ) :
    (∫ ω, (X ω - estimate P X Y (Y ω)) ^ 2 ∂P) ≤
      ∫ ω, (X ω - (a + b * (Y ω - P[Y]))) ^ 2 ∂P := by
  have hvar : 0 ≤ Var[Y; P] := variance_nonneg Y P
  unfold estimate
  rw [affine_risk_decomposition hX hY hv, affine_risk_decomposition hX hY hv]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hvar))
    (le_add_of_nonneg_right (sq_nonneg _))

private def residualMap (k : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  (fst - k • snd).prod snd

private theorem residual_gaussian_pair (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasGaussianLaw (fun ω ↦ (X ω - gain P X Y * Y ω, Y ω)) P := by
  simpa [residualMap, smul_eq_mul] using h.map_fun (residualMap (gain P X Y))

/-- Gaussian orthogonality gives independence of the projection residual and
the observation, including when the state posterior is singular. -/
theorem residual_independent (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hv : Var[Y; P] ≠ 0) :
    (fun ω ↦ X ω - gain P X Y * Y ω) ⟂ᵢ[P] Y :=
  (residual_gaussian_pair h).indepFun_of_covariance_eq_zero
    (residual_orthogonal h.fst.memLp_two h.snd.memLp_two hv)

/-- The observation likelihood is its prediction-error Gaussian density. -/
theorem innovation_density (h : HasGaussianLaw Y P) (hv : Var[Y; P] ≠ 0) :
    P.map Y = volume.withDensity (gaussianPDF (P[Y]) (Var[Y; P]).toNNReal) := by
  rw [h.map_eq_gaussianReal, gaussianReal_of_var_ne_zero]
  intro hz
  apply hv
  exact le_antisymm (Real.toNNReal_eq_zero.mp hz) (variance_nonneg Y P)

/-- Joint disintegration by an independent Gaussian residual.
Given an observation `y`, the first coordinate has the residual law shifted by
`gain P X Y * y`. This gives an everywhere-defined Gaussian version. -/
theorem gaussian_update_joint (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hv : Var[Y; P] ≠ 0) :
    P.map (fun ω ↦ (X ω, Y ω)) =
      ((gaussianReal (P[X] - gain P X Y * P[Y]) (updatedVariance P X Y).toNNReal).prod
        (P.map Y)).map (fun ry ↦ (ry.1 + gain P X Y * ry.2, ry.2)) := by
  let R := fun ω ↦ X ω - gain P X Y * Y ω
  let T : ℝ × ℝ → ℝ × ℝ := fun ry ↦ (ry.1 + gain P X Y * ry.2, ry.2)
  have hT : Measurable T := by
    unfold T
    fun_prop
  have hpair := residual_gaussian_pair h
  have hm : P[R] = P[X] - gain P X Y * P[Y] := by
    unfold R
    rw [integral_sub h.fst.integrable (h.snd.integrable.const_mul _), integral_const_mul]
  have hprod : P.map (fun ω ↦ (R ω, Y ω)) = (P.map R).prod (P.map Y) :=
    (residual_independent h hv).map_prod_eq_prod_map_map hpair.fst.aemeasurable h.snd.aemeasurable
  rw [← hm, ← residual_variance h.fst.memLp_two h.snd.memLp_two hv]
  change _ = ((gaussianReal (P[R]) (Var[R; P]).toNNReal).prod (P.map Y)).map T
  rw [← hpair.fst.map_eq_gaussianReal, ← hprod,
    hT.aemeasurable.map_map_of_aemeasurable hpair.aemeasurable]
  congr 1
  funext ω
  simp only [Function.comp_apply, T, R, sub_add_cancel]

/-- The shifted residual law gives the conditional state mean and covariance as
the parameters of an actual real Gaussian law for each observation value. -/
theorem gaussian_update_at (y : ℝ) :
    (gaussianReal (P[X] - gain P X Y * P[Y]) (updatedVariance P X Y).toNNReal).map
        (fun r ↦ r + gain P X Y * y) =
      gaussianReal (estimate P X Y y) (updatedVariance P X Y).toNNReal := by
  rw [gaussianReal_map_add_const]
  congr 1
  simp only [estimate]
  ring

/-- Scalar Gaussian prediction with a specified initial law and independent
centered transition noise. The result also holds for a singular initial law. -/
theorem predict_gaussian {W : Ω → ℝ} {m a : ℝ} {p q : NNReal}
    (hX : HasLaw X (gaussianReal m p) P) (hW : HasLaw W (gaussianReal 0 q) P)
    (hI : X ⟂ᵢ[P] W) :
    HasLaw (fun ω ↦ a * X ω + W ω)
      (gaussianReal (a * m) ((a ^ 2).toNNReal * p + q)) P := by
  have hAX := gaussianReal_const_mul hX a
  have hA : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
  have hi : (fun ω ↦ a * X ω) ⟂ᵢ[P] W := hI.comp hA measurable_id
  refine ⟨hAX.aemeasurable.add hW.aemeasurable, ?_⟩
  have hsum : (fun ω ↦ a * X ω) + W = (fun ω ↦ a * X ω + W ω) := by
    funext ω
    rw [Pi.add_apply]
  rw [← hsum]
  simpa only [add_zero, Real.toNNReal_of_nonneg (sq_nonneg a)] using
    gaussianReal_add_gaussianReal_of_indepFun hi hAX hW

/-- A noisy scalar measurement with independent centered measurement noise.
The observation and state are jointly Gaussian, and the observation density is obtained
from the predicted observation mean and variance. -/
theorem measurement_gaussian {V : Ω → ℝ} {m c : ℝ} {p r : NNReal}
    (hX : HasLaw X (gaussianReal m p) P) (hV : HasLaw V (gaussianReal 0 r) P)
    (hI : X ⟂ᵢ[P] V) :
    HasGaussianLaw (fun ω ↦ (X ω, c * X ω + V ω)) P ∧
      HasLaw (fun ω ↦ c * X ω + V ω)
        (gaussianReal (c * m) ((c ^ 2).toNNReal * p + r)) P := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := fst.prod (c • fst + snd)
  refine ⟨?_, predict_gaussian hX hV hI⟩
  simpa [L, fst, snd, smul_eq_mul] using
    (hI.hasGaussianLaw hX.hasGaussianLaw hV.hasGaussianLaw).map_fun L

/-- The population moments of the Gaussian measurement model give the
scalar gain and the innovation variance used at each step. -/
theorem measurement_moments {V : Ω → ℝ} {m c : ℝ} {p r : NNReal}
    (hX : HasLaw X (gaussianReal m p) P) (hV : HasLaw V (gaussianReal 0 r) P)
    (hI : X ⟂ᵢ[P] V) :
    let Y := fun ω ↦ c * X ω + V ω
    P[Y] = c * m ∧ Var[Y; P] = c ^ 2 * p + r ∧ cov[X, Y; P] = c * p := by
  dsimp only
  have hY := (measurement_gaussian (c := c) hX hV hI).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hY.integral_eq, integral_id_gaussianReal]
  · rw [hY.variance_eq, variance_id_gaussianReal, NNReal.coe_add, NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg c)]
  · have hX₂ := hX.hasGaussianLaw.memLp_two
    have hV₂ := hV.hasGaussianLaw.memLp_two
    rw [show (fun ω ↦ c * X ω + V ω) = (fun ω ↦ c * X ω) + V from rfl,
      covariance_add_right hX₂ (hX₂.const_mul c) hV₂, covariance_const_mul_right,
      hI.covariance_eq_zero hX₂ hV₂, covariance_self hX₂.aemeasurable,
      hX.variance_eq, variance_id_gaussianReal, add_zero]

/-- Independent finite prediction errors have the product Gaussian law. Each
factor with positive variance has the ordinary Gaussian density. -/
theorem finite_innovation_law {n : ℕ} {E : Fin n → Ω → ℝ} {s : Fin n → NNReal}
    (hI : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (gaussianReal 0 (s i)) P)
    (hs : ∀ i, s i ≠ 0) :
    P.map (fun ω i ↦ E i ω) = Measure.pi
      (fun i ↦ volume.withDensity (gaussianPDF 0 (s i))) := by
  rw [hI.map_fun_eq_pi_map (fun i ↦ (hE i).aemeasurable)]
  congr 1
  funext i
  rw [(hE i).map_eq, gaussianReal_of_var_ne_zero _ (hs i)]

/-- Exact finite-horizon law for a stable scalar model with transition
coefficient zero. Each state is the fresh transition noise, and each
measurement uses an independent measurement noise. The hypothesis on
shock pairs is independence across time. Both the observation likelihood
and the joint state-observation law factor into their one-period laws. -/
theorem reset_state_space_law {n : ℕ} {W V : Fin n → Ω → ℝ}
    {q r : Fin n → NNReal} (c : ℝ)
    (hW : ∀ i, HasLaw (W i) (gaussianReal 0 (q i)) P)
    (hV : ∀ i, HasLaw (V i) (gaussianReal 0 (r i)) P)
    (hwithin : ∀ i, W i ⟂ᵢ[P] V i)
    (hacross : iIndepFun (fun i ω ↦ (W i ω, V i ω)) P)
    (hs : ∀ i, (c ^ 2).toNNReal * q i + r i ≠ 0) :
    let Y := fun i ω ↦ c * W i ω + V i ω
    P.map (fun ω i ↦ Y i ω) = Measure.pi (fun i ↦ volume.withDensity
      (gaussianPDF 0 ((c ^ 2).toNNReal * q i + r i))) ∧
    P.map (fun ω i ↦ (W i ω, Y i ω)) =
      Measure.pi (fun i ↦ P.map (fun ω ↦ (W i ω, Y i ω))) := by
  dsimp only
  let Y := fun i ω ↦ c * W i ω + V i ω
  change P.map (fun ω i ↦ Y i ω) = _ ∧
    P.map (fun ω i ↦ (W i ω, Y i ω)) = _
  have hlocal (i : Fin n) := measurement_gaussian (c := c) (hW i) (hV i) (hwithin i)
  have hY : iIndepFun Y P := by
    exact hacross.comp (fun _ (p : ℝ × ℝ) ↦ c * p.1 + p.2) (fun _ ↦ by fun_prop)
  have hJoint : iIndepFun (fun i ω ↦ (W i ω, Y i ω)) P := by
    exact hacross.comp (fun _ (p : ℝ × ℝ) ↦ (p.1, c * p.1 + p.2)) (fun _ ↦ by fun_prop)
  exact ⟨finite_innovation_law hY (fun i ↦ by simpa [Y] using (hlocal i).2) hs,
    hJoint.map_fun_eq_pi_map (fun i ↦ (hlocal i).1.aemeasurable)⟩

/-- The finite prefix law in the reset model disintegrates coordinatewise
into the prediction-error laws and the translated independent residuals. -/
theorem reset_state_space_disintegration {n : ℕ} {W V : Fin n → Ω → ℝ}
    {q r : Fin n → NNReal} (c : ℝ)
    (hW : ∀ i, HasLaw (W i) (gaussianReal 0 (q i)) P)
    (hV : ∀ i, HasLaw (V i) (gaussianReal 0 (r i)) P)
    (hwithin : ∀ i, W i ⟂ᵢ[P] V i)
    (hacross : iIndepFun (fun i ω ↦ (W i ω, V i ω)) P)
    (hs : ∀ i, (c ^ 2).toNNReal * q i + r i ≠ 0) :
    let Y := fun i ω ↦ c * W i ω + V i ω
    P.map (fun ω i ↦ (W i ω, Y i ω)) =
      Measure.pi (fun i ↦
        ((gaussianReal (P[W i] - gain P (W i) (Y i) * P[Y i])
          (updatedVariance P (W i) (Y i)).toNNReal).prod
          (volume.withDensity (gaussianPDF 0 ((c ^ 2).toNNReal * q i + r i)))).map
            (fun ry ↦ (ry.1 + gain P (W i) (Y i) * ry.2, ry.2))) := by
  dsimp only
  rw [(reset_state_space_law c hW hV hwithin hacross hs).2]
  congr 1
  funext i
  have hlocal := measurement_gaussian (c := c) (hW i) (hV i) (hwithin i)
  have hv : Var[fun ω ↦ c * W i ω + V i ω; P] ≠ 0 := by
    rw [hlocal.2.variance_eq, variance_id_gaussianReal]
    exact_mod_cast hs i
  rw [gaussian_update_joint hlocal.1 hv, hlocal.2.map_eq,
    gaussianReal_of_var_ne_zero _ (hs i)] <;> simp

end Econometrics.Statistics.ScalarKalman

