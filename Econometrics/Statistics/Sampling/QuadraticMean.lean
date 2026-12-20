module

public import Econometrics.Statistics.Sampling.ProductExperiment
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Quadratic-mean differentiability for dominated experiments -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology InnerProductSpace

namespace Econometrics

/-- A dominated probability model with a chosen measurable square root of the density. -/
structure DominatedExperiment (Θ Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) where
  root : Θ → Ω → ℝ
  measurable_root : ∀ θ, Measurable (root θ)
  root_nonneg : ∀ θ x, 0 ≤ root θ x
  root_memLp : ∀ θ, MemLp (root θ) 2 ν
  integral_sq_root : ∀ θ, (∫ x, root θ x ^ 2 ∂ν) = 1

namespace DominatedExperiment

variable {Θ Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

noncomputable def density (E : DominatedExperiment Θ Ω ν) (θ : Θ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (E.root θ x ^ 2)

theorem measurable_density (E : DominatedExperiment Θ Ω ν) (θ : Θ) :
    Measurable (E.density θ) :=
  ((E.measurable_root θ).pow_const _).ennreal_ofReal

noncomputable def law (E : DominatedExperiment Θ Ω ν) (θ : Θ) : Measure Ω :=
  ν.withDensity (E.density θ)

instance (E : DominatedExperiment Θ Ω ν) (θ : Θ) : IsProbabilityMeasure (E.law θ) where
  measure_univ := by
    have hi : Integrable (fun x ↦ E.root θ x ^ 2) ν :=
      (memLp_two_iff_integrable_sq (E.root_memLp θ).aestronglyMeasurable).1 (E.root_memLp θ)
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (E.root θ x ^ 2) ∂ν) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ ↦ sq_nonneg _)),
      E.integral_sq_root, ENNReal.ofReal_one]

/-- Chosen square root as an element of the common Hilbert space. -/
noncomputable def rootLp (E : DominatedExperiment Θ Ω ν) (θ : Θ) : Lp ℝ 2 ν :=
  (E.root_memLp θ).toLp (E.root θ)

theorem rootLp_ae_eq (E : DominatedExperiment Θ Ω ν) (θ : Θ) :
    E.rootLp θ =ᵐ[ν] E.root θ :=
  (E.root_memLp θ).coeFn_toLp

theorem inner_rootLp_self (E : DominatedExperiment Θ Ω ν) (θ : Θ) :
    ⟪E.rootLp θ, E.rootLp θ⟫_ℝ = 1 := by
  rw [MeasureTheory.L2.inner_def, ← E.integral_sq_root θ]
  refine integral_congr_ae ((E.rootLp_ae_eq θ).mono fun x hx ↦ ?_)
  simp [hx, pow_two]

/-- The directional log likelihood ratio uses the two densities against the common
dominating measure. The ratio is evaluated on the support of the reference density;
Lean's real log is totalized at zero. -/
noncomputable def singleLogRatio (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ) (x : Ω) : ℝ :=
  Real.log ((E.root θ x / E.root θ₀ x) ^ 2)

noncomputable def rootIncrement (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ) (x : Ω) : ℝ :=
  2 * (E.root θ x / E.root θ₀ x - 1)

private theorem density_toReal (E : DominatedExperiment Θ Ω ν) (θ : Θ) (x : Ω) :
    (E.density θ x).toReal = E.root θ x ^ 2 :=
  ENNReal.toReal_ofReal (sq_nonneg _)

/-- The reference law gives probability zero to its zero-density set. -/
theorem law_ae_root_pos (E : DominatedExperiment Θ Ω ν) (θ : Θ) :
    ∀ᵐ x ∂(E.law θ), 0 < E.root θ x := by
  rw [law, ae_withDensity_iff (E.measurable_density θ)]
  exact Eventually.of_forall fun x hx ↦ by
    by_contra! h
    have heq : E.root θ x = 0 := le_antisymm h (E.root_nonneg θ x)
    simp [density, heq] at hx

/-- Transfer an integral from the probability law to the dominating measure. -/
theorem integral_law (E : DominatedExperiment Θ Ω ν) (θ : Θ) (f : Ω → ℝ) :
    (∫ x, f x ∂(E.law θ)) = ∫ x, E.root θ x ^ 2 * f x ∂ν := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (E.measurable_density θ)
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) f]
  simp only [density_toReal, smul_eq_mul]

theorem integrable_law_iff (E : DominatedExperiment Θ Ω ν) (θ : Θ) (f : Ω → ℝ) :
    Integrable f (E.law θ) ↔ Integrable (fun x ↦ E.root θ x ^ 2 * f x) ν := by
  rw [law, integrable_withDensity_iff_integrable_smul' (E.measurable_density θ)
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [density_toReal, smul_eq_mul]

/-- The density ratio on the reference support. Its value off that support plays
no role in the absolutely continuous part. -/
noncomputable def ratioDensity (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ) (x : Ω) :
    ℝ≥0∞ := ENNReal.ofReal ((E.root θ x / E.root θ₀ x) ^ 2)

theorem measurable_ratioDensity (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ) :
    Measurable (E.ratioDensity θ θ₀) :=
  (((E.measurable_root θ).div (E.measurable_root θ₀)).pow_const 2).ennreal_ofReal

/-- Restricting the alternative to the reference support gives the density-ratio
change of measure, even when the alternative charges points outside this support. -/
theorem law_restrict_eq_withDensity_ratio (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ) :
    (E.law θ).restrict {x | 0 < E.root θ₀ x} = (E.law θ₀).withDensity (E.ratioDensity θ θ₀) := by
  have hs : MeasurableSet {x | 0 < E.root θ₀ x} := measurableSet_lt measurable_const
    (E.measurable_root θ₀)
  rw [law, law, restrict_withDensity hs, ← withDensity_indicator hs,
    ← withDensity_mul ν (E.measurable_density θ₀)
    (E.measurable_ratioDensity θ θ₀)]
  congr 1
  funext x
  change {y | 0 < E.root θ₀ y}.indicator (E.density θ) x =
    E.density θ₀ x * E.ratioDensity θ θ₀ x
  by_cases hx : 0 < E.root θ₀ x
  · have hx' : x ∈ {y | 0 < E.root θ₀ y} := hx
    rw [Set.indicator_of_mem hx', density, density, ratioDensity,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  · have hx' : x ∉ {y | 0 < E.root θ₀ y} := hx
    rw [Set.indicator_of_notMem hx']
    have he : E.root θ₀ x = 0 := le_antisymm (le_of_not_gt hx) (E.root_nonneg _ _)
    simp [density, he]

/-- The Radon–Nikodym derivative of the alternative product relative to the reference
product is represented by the product of the density ratios on the reference support. -/
theorem rnDeriv_pi_ratio (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ)
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ E.law θ).rnDeriv (Measure.pi fun _ : Fin n ↦ E.law θ₀)
      =ᵐ[Measure.pi fun _ : Fin n ↦ E.law θ₀] fun x ↦ ∏ i, E.ratioDensity θ θ₀ (x i) := by
  classical
  let A : Set Ω := {x | 0 < E.root θ₀ x}
  let B : Set (Fin n → Ω) := Set.pi Set.univ fun _ ↦ A
  have hA : MeasurableSet A := measurableSet_lt measurable_const (E.measurable_root θ₀)
  have hB : MeasurableSet B := MeasurableSet.pi Set.countable_univ (fun _ _ ↦ hA)
  let Q := Measure.pi fun _ : Fin n ↦ E.law θ
  let P₀ := Measure.pi fun _ : Fin n ↦ E.law θ₀
  have hPos : ∀ᵐ x ∂P₀, x ∈ B := by
    have h := ae_all_iff.2 fun i : Fin n ↦
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ E.law θ₀) (i := i)
        (E.law_ae_root_pos θ₀)
    exact h.mono fun _ hx i _ ↦ hx i
  have hRD := Measure.rnDeriv_restrict Q P₀ hB
  have hRestrict : Q.restrict B = P₀.withDensity (fun x ↦ ∏ i, E.ratioDensity θ θ₀ (x i)) := by
    unfold Q B P₀
    rw [Measure.restrict_pi_pi]
    have hfin : IsFiniteMeasure ((E.law θ₀).withDensity (E.ratioDensity θ θ₀)) := by
      rw [← E.law_restrict_eq_withDensity_ratio θ θ₀]
      infer_instance
    have hc : (fun _ : Fin n ↦ (E.law θ).restrict A) =
        (fun _ : Fin n ↦ (E.law θ₀).withDensity (E.ratioDensity θ θ₀)) :=
      funext fun _ ↦ E.law_restrict_eq_withDensity_ratio θ θ₀
    rw [hc]
    exact @pi_withDensity_eq (Fin n) _ (fun _ ↦ Ω) _ (fun _ ↦ E.law θ₀) _
      (fun _ ↦ E.ratioDensity θ θ₀) (fun _ ↦ E.measurable_ratioDensity θ θ₀) (fun _ ↦ hfin)
  have hprod : Measurable (fun x : Fin n → Ω ↦ ∏ i, E.ratioDensity θ θ₀ (x i)) :=
    Finset.measurable_prod _ (fun i _ ↦ (E.measurable_ratioDensity θ θ₀).comp
      (measurable_pi_apply i))
  have hp := Measure.rnDeriv_withDensity P₀ hprod
  rw [← hRestrict] at hp
  filter_upwards [hPos, hRD, hp] with x hx hp1 hp2
  rw [Set.indicator_of_mem hx] at hp1
  exact hp1.symm.trans hp2

/-- The mean increment is the negative squared Hellinger distance in the convention
without a factor of one half. The right side is integrated on the full dominating
space, so this calculation allows the alternative law to charge the reference zero set. -/
theorem integral_rootIncrement (E : DominatedExperiment Θ Ω ν) (θ θ₀ : Θ) :
    (∫ x, E.rootIncrement θ θ₀ x ∂(E.law θ₀)) =
      -(∫ x, (E.root θ x - E.root θ₀ x) ^ 2 ∂ν) := by
  have hmul : Integrable (fun x ↦ E.root θ x * E.root θ₀ x) ν := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (E.rootLp θ) (E.rootLp θ₀)).congr ?_
    filter_upwards [E.rootLp_ae_eq θ, E.rootLp_ae_eq θ₀] with x hx hx₀
    simp [hx, hx₀, mul_comm]
  have hs (t : Θ) : Integrable (fun x ↦ E.root t x ^ 2) ν :=
    (memLp_two_iff_integrable_sq (E.root_memLp t).aestronglyMeasurable).1 (E.root_memLp t)
  have hm : Integrable (fun x ↦ 2 * (E.root θ x * E.root θ₀ x)) ν := hmul.const_mul 2
  rw [E.integral_law]
  have h₁ :
      (fun x ↦ E.root θ₀ x ^ 2 * E.rootIncrement θ θ₀ x) =
      fun x ↦ 2 * (E.root θ x * E.root θ₀ x) - 2 * E.root θ₀ x ^ 2 := by
    funext x
    by_cases h : E.root θ₀ x = 0
    · simp [h]
    · unfold rootIncrement
      field_simp
  have h₂ :
      (fun x ↦ (E.root θ x - E.root θ₀ x) ^ 2) =
      fun x ↦ (E.root θ x ^ 2 + E.root θ₀ x ^ 2) - 2 * (E.root θ x * E.root θ₀ x) := by
    funext x
    ring
  have hsum : Integrable (fun x ↦ E.root θ x ^ 2 + E.root θ₀ x ^ 2) ν :=
    (hs θ).add (hs θ₀)
  rw [h₁, h₂, integral_sub hm ((hs θ₀).const_mul 2), integral_sub hsum hm,
    integral_add (hs θ) (hs θ₀), integral_const_mul, integral_const_mul,
    E.integral_sq_root, E.integral_sq_root]
  ring

end DominatedExperiment

/-- Directional score of a finite-dimensional model. -/
def directionalScore {d : ℕ} {Ω : Type*} (s : Fin d → Ω → ℝ) (h : Fin d → ℝ) (x : Ω) : ℝ :=
  ∑ j, h j * s j x

/-- The weighted score represents the Fréchet derivative of the root density in
the common L² space. The representation is also imposed where the true density vanishes. -/
structure QuadraticMeanDifferentiable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} (E : DominatedExperiment (Fin d → ℝ) Ω ν) (θ₀ : Fin d → ℝ)
    (s : Fin d → Ω → ℝ) where
  measurable_score : ∀ j, Measurable (s j)
  derivative : (Fin d → ℝ) →L[ℝ] Lp ℝ 2 ν
  hasFDerivAt : HasFDerivAt E.rootLp derivative θ₀
  derivative_ae_eq : ∀ h, derivative h =ᵐ[ν] fun x ↦ directionalScore s h x * E.root θ₀ x / 2

namespace QuadraticMeanDifferentiable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {E : DominatedExperiment (Fin d → ℝ) Ω ν} {θ₀ : Fin d → ℝ} {s : Fin d → Ω → ℝ}

theorem measurable_directionalScore (D : QuadraticMeanDifferentiable E θ₀ s) (h : Fin d → ℝ) :
    Measurable (directionalScore s h) :=
  Finset.measurable_sum _ (fun j _ ↦ (D.measurable_score j).const_mul _)

theorem memLp_directionalScore (D : QuadraticMeanDifferentiable E θ₀ s) (h : Fin d → ℝ) :
    MemLp (directionalScore s h) 2 (E.law θ₀) := by
  apply (memLp_two_iff_integrable_sq (D.measurable_directionalScore h).aestronglyMeasurable).2
  apply (E.integrable_law_iff θ₀ _).2
  have hi := (memLp_two_iff_integrable_sq (Lp.memLp (D.derivative h)).aestronglyMeasurable).1
    (Lp.memLp (D.derivative h))
  refine (hi.const_mul 4).congr ?_
  filter_upwards [D.derivative_ae_eq h] with x hx
  rw [hx]
  ring

theorem integral_directionalScore_eq_zero (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) : (∫ x, directionalScore s h x ∂(E.law θ₀)) = 0 := by
  have hconst : (fun θ ↦ ⟪E.rootLp θ, E.rootLp θ⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
    funext E.inner_rootLp_self
  have hzero : HasFDerivAt (fun θ ↦ ⟪E.rootLp θ, E.rootLp θ⟫_ℝ)
      (0 : (Fin d → ℝ) →L[ℝ] ℝ) θ₀ := by
    rw [hconst]
    exact hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ₀
  have heq := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L h)
    ((D.hasFDerivAt.inner ℝ D.hasFDerivAt).unique hzero)
  change ⟪E.rootLp θ₀, D.derivative h⟫_ℝ + ⟪D.derivative h, E.rootLp θ₀⟫_ℝ = 0 at heq
  rw [real_inner_comm (E.rootLp θ₀)] at heq
  have hinner : ⟪E.rootLp θ₀, D.derivative h⟫_ℝ = 0 := by linarith
  rw [E.integral_law]
  calc
    _ = ∫ x, 2 * ⟪E.rootLp θ₀ x, D.derivative h x⟫_ℝ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [E.rootLp_ae_eq θ₀, D.derivative_ae_eq h] with x hx hx'
      rw [hx, hx', Real.inner_apply]
      ring
    _ = 0 := by rw [integral_const_mul, ← MeasureTheory.L2.inner_def, hinner, mul_zero]

/-- Directional root-density difference quotients converge in the full dominating
space, including the zero set of the reference density. -/
theorem tendsto_rootDifferenceQuotient (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (E.rootLp (θ₀ + t • h) - E.rootLp θ₀))
      (𝓝[≠] 0) (𝓝 (D.derivative h)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add θ₀
  have hdr := D.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa [Function.comp_def] using hdr.tendsto_slope_zero

/-- Fisher information as the matrix of score second moments. -/
noncomputable def informationMatrix (E : DominatedExperiment (Fin d → ℝ) Ω ν)
    (θ₀ : Fin d → ℝ) (s : Fin d → Ω → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k ↦ ∫ x, s j x * s k x ∂(E.law θ₀)

/-- Variance of the directional score. -/
noncomputable def directionalInformation (E : DominatedExperiment (Fin d → ℝ) Ω ν)
    (θ₀ : Fin d → ℝ) (s : Fin d → Ω → ℝ) (h : Fin d → ℝ) : ℝ :=
  ∫ x, directionalScore s h x ^ 2 ∂(E.law θ₀)

theorem directionalInformation_eq_derivative_norm (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) : directionalInformation E θ₀ s h = 4 * ‖D.derivative h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← integral_const_mul,
    directionalInformation, E.integral_law]
  refine integral_congr_ae ?_
  filter_upwards [D.derivative_ae_eq h] with x hx
  rw [hx, Real.inner_apply]
  ring

private theorem integral_sq_ofLp (f : Lp ℝ 2 ν) : (∫ x, f x ^ 2 ∂ν) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp [pow_two]

private theorem rootIncrementError_sq_le (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) (t : ℝ) :
    let g := fun x ↦ t⁻¹ * E.rootIncrement (θ₀ + t • h) θ₀ x - directionalScore s h x
    let R := t⁻¹ • (E.rootLp (θ₀ + t • h) - E.rootLp θ₀) - D.derivative h
    MemLp g 2 (E.law θ₀) ∧ (∫ x, g x ^ 2 ∂(E.law θ₀)) ≤ 4 * ‖R‖ ^ 2 := by
  dsimp only
  let g := fun x ↦ t⁻¹ * E.rootIncrement (θ₀ + t • h) θ₀ x - directionalScore s h x
  let R := t⁻¹ • (E.rootLp (θ₀ + t • h) - E.rootLp θ₀) - D.derivative h
  change MemLp g 2 (E.law θ₀) ∧ (∫ x, g x ^ 2 ∂(E.law θ₀)) ≤ 4 * ‖R‖ ^ 2
  have hgm : Measurable g := by
    unfold g DominatedExperiment.rootIncrement
    exact (((E.measurable_root (θ₀ + t • h)).div (E.measurable_root θ₀)).sub_const 1
      |>.const_mul 2 |>.const_mul t⁻¹).sub (D.measurable_directionalScore h)
  have hRm : Integrable (fun x ↦ R x ^ 2) ν :=
    (memLp_two_iff_integrable_sq (Lp.memLp R).aestronglyMeasurable).1 (Lp.memLp R)
  have hbound : ∀ᵐ x ∂ν, E.root θ₀ x ^ 2 * g x ^ 2 ≤ 4 * R x ^ 2 := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (E.rootLp (θ₀ + t • h) - E.rootLp θ₀))
      (D.derivative h), Lp.coeFn_smul t⁻¹ (E.rootLp (θ₀ + t • h) - E.rootLp θ₀),
      Lp.coeFn_sub (E.rootLp (θ₀ + t • h)) (E.rootLp θ₀),
      E.rootLp_ae_eq (θ₀ + t • h), E.rootLp_ae_eq θ₀, D.derivative_ae_eq h]
      with x hR hsm hsub hx hx₀ hD
    by_cases hz : E.root θ₀ x = 0
    · rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      positivity
    · unfold R
      rw [hR]
      simp only [Pi.sub_apply]
      rw [hsm]
      simp only [Pi.smul_apply]
      rw [hsub]
      simp only [smul_eq_mul, Pi.sub_apply]
      rw [hx, hx₀, hD]
      unfold g DominatedExperiment.rootIncrement
      apply le_of_eq
      field_simp
      ring
  have hgi : Integrable (fun x ↦ E.root θ₀ x ^ 2 * g x ^ 2) ν :=
    (hRm.const_mul 4).mono'
      (((E.measurable_root θ₀).pow_const 2).mul (hgm.pow_const 2)).aestronglyMeasurable
      (hbound.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hx)
  refine ⟨(memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2
    ((E.integrable_law_iff θ₀ _).2 hgi), ?_⟩
  rw [E.integral_law, ← integral_sq_ofLp, ← integral_const_mul]
  exact integral_mono_ae hgi (hRm.const_mul 4) hbound

theorem rootIncrementError_memLp (D : QuadraticMeanDifferentiable E θ₀ s)
    (h : Fin d → ℝ) (t : ℝ) :
    MemLp (fun x ↦ t⁻¹ * E.rootIncrement (θ₀ + t • h) θ₀ x - directionalScore s h x)
      2 (E.law θ₀) :=
  (D.rootIncrementError_sq_le h t).1

/-- The rescaled square-root likelihood increment converges to the directional score
in quadratic mean under the reference law. -/
theorem tendsto_rootIncrement_error (D : QuadraticMeanDifferentiable E θ₀ s) (h : Fin d → ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x,
      (t⁻¹ * E.rootIncrement (θ₀ + t • h) θ₀ x - directionalScore s h x) ^ 2 ∂(E.law θ₀))
      (𝓝[≠] 0) (𝓝 0) := by
  have hr := (D.tendsto_rootDifferenceQuotient h).sub
    (tendsto_const_nhds (x := D.derivative h))
  have hupper : Tendsto (fun t : ℝ ↦
      4 * ‖t⁻¹ • (E.rootLp (θ₀ + t • h) - E.rootLp θ₀) - D.derivative h‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hr.norm.pow 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _))
    (fun t ↦ (D.rootIncrementError_sq_le h t).2)

end QuadraticMeanDifferentiable

end Econometrics
