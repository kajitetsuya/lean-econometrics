module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Two-stage least squares

We work with the instrument Gram matrix, the instrument–regressor cross moment, and the
instrument–outcome moment. Inversion uses mathlib's total matrix inverse. Statistical
claims are made at nonsingular population moments.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators ProbabilityTheory

namespace Econometrics.Estimation

variable {I K N : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- The second-stage Gram matrix, with weight equal to the inverse instrument Gram matrix. -/
noncomputable def ivNormal (A : Matrix I K ℝ) (G : Matrix I I ℝ) : Matrix K K ℝ :=
  Aᵀ * G⁻¹ * A

/-- A positive definite instrument Gram and full column rank give both determinant
conditions used in the regular 2SLS results. -/
theorem iv_nonsingular_of_posDef_of_injective (A : Matrix I K ℝ) (G : Matrix I I ℝ)
    (hG : G.PosDef) (hA : Function.Injective A.mulVec) :
    G.det ≠ 0 ∧ (ivNormal A G).det ≠ 0 := by
  have hNormal : (ivNormal A G).PosDef := by
    simpa only [ivNormal, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.inv.conjTranspose_mul_mul_same hA
  exact ⟨hG.det_pos.ne', hNormal.det_pos.ne'⟩

/-- The linear loading of the instrument–outcome moment in 2SLS. -/
noncomputable def ivLoading (A : Matrix I K ℝ) (G : Matrix I I ℝ) : Matrix K I ℝ :=
  (ivNormal A G)⁻¹ * Aᵀ * G⁻¹

/-- Two-stage least squares evaluated at the cross moment, instrument Gram, and outcome moment. -/
noncomputable def twoStageLeastSquares (A : Matrix I K ℝ) (G : Matrix I I ℝ) (q : I → ℝ) :
    K → ℝ :=
  ivLoading A G *ᵥ q

/-- The sample projection formula and the moment formula give the same coefficient. -/
theorem twoStageLeastSquares_sample [Fintype N] (X : Matrix N K ℝ) (Z : Matrix N I ℝ)
    (y : N → ℝ) :
    twoStageLeastSquares (Zᵀ * X) (Zᵀ * Z) (Zᵀ *ᵥ y) =
      (Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * X)⁻¹ *ᵥ
        ((Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ)) *ᵥ y) := by
  simp only [twoStageLeastSquares, ivLoading, ivNormal, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem ivLoading_mul (A : Matrix I K ℝ) (G : Matrix I I ℝ)
    (hN : (ivNormal A G).det ≠ 0) :
    ivLoading A G * A = 1 := by
  calc
    _ = (ivNormal A G)⁻¹ * ivNormal A G := by
      simp only [ivLoading, ivNormal, Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN)

/-- On the nonsingular sample domain, the coefficient error is the loading times the
structural residual moment. -/
theorem twoStageLeastSquares_sub (A : Matrix I K ℝ) (G : Matrix I I ℝ) (q : I → ℝ)
    (β : K → ℝ) (hN : (ivNormal A G).det ≠ 0) :
    twoStageLeastSquares A G q - β = ivLoading A G *ᵥ (q - A *ᵥ β) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ivLoading_mul A G hN, Matrix.one_mulVec]
  rfl

/-- Normalizing the coefficient error is equivalent to applying its loading to the
identically normalized structural score. -/
theorem twoStageLeastSquares_scaled_sub (A : Matrix I K ℝ) (G : Matrix I I ℝ) (q : I → ℝ)
    (β : K → ℝ) (scale : ℝ) (hN : (ivNormal A G).det ≠ 0) :
    scale • (twoStageLeastSquares A G q - β) =
      ivLoading A G *ᵥ (scale • (q - A *ᵥ β)) := by
  rw [twoStageLeastSquares_sub A G q β hN, Matrix.mulVec_smul]

/-- Valid population instruments give the equation `q = Aβ`. At a nonsingular second-stage
Gram matrix the population 2SLS coefficient is the structural coefficient. -/
theorem twoStageLeastSquares_eq_of_valid (A : Matrix I K ℝ) (G : Matrix I I ℝ) (q : I → ℝ)
    (β : K → ℝ) (hN : (ivNormal A G).det ≠ 0) (hValid : q = A *ᵥ β) :
    twoStageLeastSquares A G q = β := by
  rw [twoStageLeastSquares, hValid, Matrix.mulVec_mulVec, ivLoading_mul A G hN, Matrix.one_mulVec]

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
/-- With one instrument, one regressor, and unit instrument Gram, 2SLS is the ratio
of the instrument–outcome and instrument–regressor moments. -/
theorem twoStageLeastSquares_fin1 (a q : ℝ) (ha : a ≠ 0) :
    twoStageLeastSquares (Matrix.of (fun _ _ : Fin 1 => a)) 1 (fun _ => q) 0 = q / a := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => a
  have hN : (ivNormal A 1).det ≠ 0 := by
    simp [ivNormal, A, Matrix.mul_apply, ha]
  have hValid : (fun _ : Fin 1 => q) = A *ᵥ (fun _ => q / a) := by
    funext i
    simp [A, Matrix.mulVec, dotProduct, ← mul_div_assoc, mul_comm a q, ha]
  exact congrFun (twoStageLeastSquares_eq_of_valid A 1 _ _ hN hValid) 0

omit [Fintype K] [DecidableEq K] in
/-- Continuity of the total matrix inverse at nonsingular real matrices. -/
theorem continuousAt_inv_realMatrix (G : Matrix I I ℝ) (hG : G.det ≠ 0) :
    ContinuousAt (fun M : Matrix I I ℝ => M⁻¹) G := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hG

omit [Fintype K] [DecidableEq K] in
/-- The second-stage Gram matrix is continuous at a nonsingular instrument Gram matrix. -/
theorem continuousAt_ivNormal (A : Matrix I K ℝ) (G : Matrix I I ℝ) (hG : G.det ≠ 0) :
    ContinuousAt (fun p : Matrix I K ℝ × Matrix I I ℝ => ivNormal p.1 p.2) (A, G) := by
  have hInv : ContinuousAt (fun p : Matrix I K ℝ × Matrix I I ℝ => p.2⁻¹) (A, G) :=
    (continuousAt_inv_realMatrix G hG).comp continuous_snd.continuousAt
  unfold ivNormal
  fun_prop

/-- The loading is continuous at jointly nonsingular instrument and second-stage Gram matrices. -/
theorem continuousAt_ivLoading (A : Matrix I K ℝ) (G : Matrix I I ℝ) (hG : G.det ≠ 0)
    (hN : (ivNormal A G).det ≠ 0) :
    ContinuousAt (fun p : Matrix I K ℝ × Matrix I I ℝ => ivLoading p.1 p.2) (A, G) := by
  have hInv : ContinuousAt (fun p : Matrix I K ℝ × Matrix I I ℝ => p.2⁻¹) (A, G) :=
    (continuousAt_inv_realMatrix G hG).comp continuous_snd.continuousAt
  let normal : Matrix I K ℝ × Matrix I I ℝ → Matrix K K ℝ := fun p => ivNormal p.1 p.2
  have hNormal : ContinuousAt normal (A, G) := continuousAt_ivNormal A G hG
  have hInvert : ContinuousAt (fun m : Matrix K K ℝ => m⁻¹) (normal (A, G)) :=
    continuousAt_inv_realMatrix (I := K) (normal (A, G)) hN
  have hNormalInv := hInvert.comp hNormal
  have hTranspose : ContinuousAt (fun p : Matrix I K ℝ × Matrix I I ℝ => p.1ᵀ) (A, G) :=
    continuous_fst.matrix_transpose.continuousAt
  have hMul₁ : Continuous (fun p : Matrix K K ℝ × Matrix K I ℝ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hMul₂ : Continuous (fun p : Matrix K I ℝ × Matrix I I ℝ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hWeighted := hMul₁.continuousAt.comp' (hNormalInv.prodMk hTranspose)
  exact hMul₂.continuousAt.comp' (hWeighted.prodMk hInv)

/-- Validity, full rank, and convergence of the three sample moments imply deterministic
convergence of the coefficient. -/
theorem tendsto_twoStageLeastSquares {J : Type*} {l : Filter J}
    {Aₙ : J → Matrix I K ℝ} {Gₙ : J → Matrix I I ℝ} {qₙ : J → I → ℝ}
    {A : Matrix I K ℝ} {G : Matrix I I ℝ} {q : I → ℝ} {β : K → ℝ}
    (hA : Tendsto Aₙ l (𝓝 A)) (hGₙ : Tendsto Gₙ l (𝓝 G)) (hq : Tendsto qₙ l (𝓝 q))
    (hG : G.det ≠ 0) (hN : (ivNormal A G).det ≠ 0) (hValid : q = A *ᵥ β) :
    Tendsto (fun n => twoStageLeastSquares (Aₙ n) (Gₙ n) (qₙ n)) l (𝓝 β) := by
  rw [← twoStageLeastSquares_eq_of_valid A G q β hN hValid]
  have hLoading := (continuousAt_ivLoading A G hG hN).tendsto.comp (hA.prodMk_nhds hGₙ)
  exact ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hLoading.prodMk_nhds hq)

local instance {m n : Type*} [Finite m] [Finite n] :
    SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

omit [Fintype K] [DecidableEq K] in
/-- The total inverse is measurable on the entire space, including singular matrices. -/
theorem measurable_inv_realMatrix : Measurable (fun G : Matrix I I ℝ => G⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private theorem measurable_ivLoading :
    Measurable (fun p : Matrix I K ℝ × Matrix I I ℝ => ivLoading p.1 p.2) := by
  have hWeight : Measurable (fun p : Matrix I K ℝ × Matrix I I ℝ => p.2⁻¹) :=
    measurable_inv_realMatrix.comp measurable_snd
  have hTranspose : Measurable (fun p : Matrix I K ℝ × Matrix I I ℝ => p.1ᵀ) :=
    continuous_fst.matrix_transpose.measurable
  have hWeighted :
      Measurable (fun p : Matrix I K ℝ × Matrix I I ℝ => p.1ᵀ * p.2⁻¹) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp (hTranspose.prodMk hWeight)
  have hNormal : Measurable (fun p : Matrix I K ℝ × Matrix I I ℝ => ivNormal p.1 p.2) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp (hWeighted.prodMk measurable_fst)
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp
    (((continuous_fst.matrix_mul continuous_snd).measurable.comp
      ((measurable_inv_realMatrix.comp hNormal).prodMk hTranspose)).prodMk hWeight)

private theorem eventually_iv_nonsingular {J : Type*} {l : Filter J}
    {p : J → Matrix I K ℝ × Matrix I I ℝ} {A : Matrix I K ℝ} {G : Matrix I I ℝ}
    (hp : Tendsto p l (𝓝 (A, G))) (hG : G.det ≠ 0) (hN : (ivNormal A G).det ≠ 0) :
    ∀ᶠ n in l, (p n).2.det ≠ 0 ∧ (ivNormal (p n).1 (p n).2).det ≠ 0 := by
  have hGram := (continuous_snd.matrix_det.tendsto (A, G)).comp hp
  have hNormal := (continuous_id.matrix_det.tendsto (ivNormal A G)).comp
    ((continuousAt_ivNormal A G hG).tendsto.comp hp)
  exact (hGram.eventually_ne hG).and (hNormal.eventually_ne hN)

section Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']

omit [IsProbabilityMeasure P] in
/-- Under moment consistency and population nonsingularity, the probability that either
sample Gram matrix is singular tends to zero. -/
theorem tendsto_iv_rankFailure
    {p : ℕ → Ω → Matrix I K ℝ × Matrix I I ℝ}
    {A : Matrix I K ℝ} {G : Matrix I I ℝ}
    (hp : TendstoInMeasure P p atTop (fun _ => (A, G)))
    (hG : G.det ≠ 0) (hN : (ivNormal A G).det ≠ 0) :
    Tendsto (fun n => P {ω | (p n ω).2.det = 0 ∨ (ivNormal (p n ω).1 (p n ω).2).det = 0})
      atTop (𝓝 0) := by
  have hGood : {m : Matrix I K ℝ × Matrix I I ℝ |
      m.2.det ≠ 0 ∧ (ivNormal m.1 m.2).det ≠ 0} ∈ 𝓝 (A, G) :=
    eventually_iv_nonsingular tendsto_id hG hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hGood
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hp ε hε) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hbad
  change ε ≤ dist (p n ω) (A, G)
  by_contra! hdist
  have hgood := hball hdist
  exact hbad.elim hgood.1 hgood.2

/-- Transfer a structural score CLT to the normalized 2SLS coefficient error. Singular
sample moments are allowed. The exact score identity is used on samples of asymptotically
full probability. -/
theorem tendstoInDistribution_twoStageLeastSquares
    {Aₙ : ℕ → Ω → Matrix I K ℝ} {Gₙ : ℕ → Ω → Matrix I I ℝ} {qₙ : ℕ → Ω → I → ℝ}
    {A : Matrix I K ℝ} {G : Matrix I I ℝ} {q : I → ℝ} {β : K → ℝ}
    {S : Ω' → I → ℝ} (scale : ℕ → ℝ)
    (hMoments : TendstoInMeasure P (fun n ω => (Aₙ n ω, Gₙ n ω)) atTop (fun _ => (A, G)))
    (hMomentsMeas : ∀ n, AEMeasurable (fun ω => (Aₙ n ω, Gₙ n ω)) P)
    (hqMeas : ∀ n, AEMeasurable (qₙ n) P)
    (hG : G.det ≠ 0) (hN : (ivNormal A G).det ≠ 0) (hValid : q = A *ᵥ β)
    (hScore : TendstoInDistribution
      (fun n ω => scale n • ((qₙ n ω - Aₙ n ω *ᵥ β) - (q - A *ᵥ β))) atTop S (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω => scale n •
        (twoStageLeastSquares (Aₙ n ω) (Gₙ n ω) (qₙ n ω) - twoStageLeastSquares A G q))
      atTop (fun ω => ivLoading A G *ᵥ S ω) (fun _ => P) P' := by
  simp only [hValid, sub_self, sub_zero] at hScore
  rw [twoStageLeastSquares_eq_of_valid A G q β hN hValid]
  let score (n : ℕ) (ω : Ω) : I → ℝ := scale n • (qₙ n ω - Aₙ n ω *ᵥ β)
  let loading (n : ℕ) (ω : Ω) : Matrix K I ℝ := ivLoading (Aₙ n ω) (Gₙ n ω)
  let fit (n : ℕ) (ω : Ω) : K → ℝ := scale n •
    (twoStageLeastSquares (Aₙ n ω) (Gₙ n ω) (qₙ n ω) - β)
  have hMeas : Measurable (fun p : Matrix I K ℝ × Matrix I I ℝ => ivLoading p.1 p.2) :=
    measurable_ivLoading
  have hLoadMeas (n : ℕ) : AEMeasurable (loading n) P := by
    let source (ω : Ω) : Matrix I K ℝ × Matrix I I ℝ := (Aₙ n ω, Gₙ n ω)
    let load (p : Matrix I K ℝ × Matrix I I ℝ) : Matrix K I ℝ := ivLoading p.1 p.2
    change AEMeasurable (load ∘ source) P
    have hSource : AEMeasurable source P := hMomentsMeas n
    have hLoadFn : Measurable load := hMeas
    exact hLoadFn.comp_aemeasurable hSource
  have hLoad : TendstoInMeasure P loading atTop (fun _ => ivLoading A G) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (continuousAt_ivLoading A G hG hN) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp hMoments δ hδ) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hdist
    change δ ≤ dist (Aₙ n ω, Gₙ n ω) (A, G)
    by_contra! hsmall
    exact (not_lt_of_ge hdist) (hclose hsmall)
  let loadingFn (n : ℕ) (ω : Ω) : K → I → ℝ := loading n ω
  let loadLimit : K → I → ℝ := ivLoading A G
  have hLoadFn : TendstoInMeasure P loadingFn atTop (fun _ => loadLimit) := hLoad
  have hLoadFnMeas (n : ℕ) : AEMeasurable (loadingFn n) P := hLoadMeas n
  have hMult : Continuous (fun p : (I → ℝ) × (K → I → ℝ) => Matrix.of p.2 *ᵥ p.1) :=
    continuous_snd.matrix_mulVec continuous_fst
  let loaded (n : ℕ) (ω : Ω) := loading n ω *ᵥ score n ω
  have hLoaded : TendstoInDistribution loaded atTop
      (fun ω => ivLoading A G *ᵥ S ω) (fun _ => P) P' :=
    hScore.continuous_comp_prodMk_of_tendstoInMeasure_const
      (Y := loadingFn) (c := loadLimit) hMult hLoadFn hLoadFnMeas
  have hFitMeas (n : ℕ) : AEMeasurable (fit n) P := by
    have hFit := hMult.measurable.comp_aemeasurable ((hqMeas n).prodMk (hLoadFnMeas n))
    let center (x : K → ℝ) : K → ℝ := scale n • (x - β)
    have hCenter : Continuous center := by
      unfold center
      fun_prop
    exact hCenter.measurable.comp_aemeasurable hFit
  refine tendstoInDistribution_of_tendstoInMeasure_sub fit _ hLoaded ?_ hFitMeas
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iv_rankFailure hMoments hG hN) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hdist
  by_cases hNormal : (ivNormal (Aₙ n ω) (Gₙ n ω)).det = 0
  · exact Or.inr hNormal
  · have hsame : fit n ω = loaded n ω :=
      twoStageLeastSquares_scaled_sub _ _ _ _ _ hNormal
    change ε ≤ dist (fit n ω - loaded n ω) 0 at hdist
    simp [hsame, not_le_of_gt hε] at hdist

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
/-- A fixed linear contrast transfers a finite-dimensional coefficient limit to a scalar
limit, which can then be studentized. -/
theorem tendstoInDistribution_linearContrast (C : (K → ℝ) →ₗ[ℝ] ℝ)
    {X : ℕ → Ω → K → ℝ} {Y : Ω' → K → ℝ}
    (h : TendstoInDistribution X atTop Y (fun _ => P) P') :
    TendstoInDistribution (fun n ω => C (X n ω)) atTop (fun ω => C (Y ω))
      (fun _ => P) P' :=
  h.continuous_comp C.continuous_of_finiteDimensional

/-- The covariance matrix of the coordinates of a finite random vector. -/
noncomputable def scoreCovariance (P : Measure Ω) (S : Ω → I → ℝ) : Matrix I I ℝ :=
  fun i j => cov[fun ω => S ω i, fun ω => S ω j; P]

omit [Fintype K] [DecidableEq I] [DecidableEq K] in
/-- A linear loading propagates the score covariance as `B Ω Bᵀ`. -/
theorem scoreCovariance_mulVec (B : Matrix K I ℝ) (S : Ω → I → ℝ)
    (hS : ∀ i, MemLp (fun ω => S ω i) 2 P) :
    scoreCovariance P (fun ω => B *ᵥ S ω) = B * scoreCovariance P S * Bᵀ := by
  ext i j
  change cov[(fun ω => ∑ u, B i u * S ω u), (fun ω => ∑ v, B j v * S ω v); P] = _
  rw [covariance_fun_sum_fun_sum (fun u => (hS u).const_mul (B i u))
    (fun v => (hS v).const_mul (B j v))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
    Matrix.transpose_apply, scoreCovariance, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq I] [DecidableEq K] in
/-- The loading of a Gaussian score is Gaussian with covariance `B Ω Bᵀ`. -/
theorem gaussian_mulVec_hasCovariance (B : Matrix K I ℝ) (S : Ω → I → ℝ)
    (hS : HasGaussianLaw S P) :
    HasGaussianLaw (fun ω => B *ᵥ S ω) P ∧
      scoreCovariance P (fun ω => B *ᵥ S ω) = B * scoreCovariance P S * Bᵀ := by
  let L : (I → ℝ) →L[ℝ] (K → ℝ) :=
    { toLinearMap := B.mulVecLin
      cont := continuous_const.matrix_mulVec continuous_id }
  exact ⟨hS.map_fun L, scoreCovariance_mulVec B S fun i => (hS.eval i).memLp_two⟩

end Probability

end Econometrics.Estimation
