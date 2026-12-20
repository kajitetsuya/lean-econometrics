module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Population partialling-out scores

The score uses outcome and treatment regressions on the same covariates.
-/

@[expose] public section

open MeasureTheory

namespace Econometrics.Estimation.PartiallyLinear

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)

/-- The population pairing of two square integrable real functions. -/
noncomputable def pairing (f g : Ω → ℝ) : ℝ := ∫ ω, f ω * g ω ∂μ

/-- A conditionally centered residual is orthogonal to covariate-measurable directions. -/
theorem pairing_eq_zero_of_condExp [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (v f : Ω → ℝ) (hv : MemLp v 2 μ) (hf : MemLp f 2 μ)
    (hfMeas : StronglyMeasurable[m] f) (hvZero : μ[v | m] =ᵐ[μ] 0) :
    @pairing Ω mΩ μ f v = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have hInt : Integrable v μ := hv.integrable (by norm_num)
  have hProd : Integrable (f * v) μ := hf.integrable_mul hv
  have h := condExp_mul_of_stronglyMeasurable_left hfMeas hProd hInt
  have hZ : μ[f * v | m] =ᵐ[μ] 0 := by
    filter_upwards [h, hvZero] with ω ho hz
    simpa [hz] using ho
  have hi : (∫ ω, (μ[f * v | m]) ω ∂μ) = 0 := integral_eq_zero_of_ae hZ
  exact (integral_condExp (μ := μ) (f := f * v) hm).symm.trans hi

private theorem pair_sub_left (f g h : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    pairing μ (f - g) h = pairing μ f h - pairing μ g h := by
  unfold pairing
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub (hf.integrable_mul hh) (hg.integrable_mul hh)

private theorem pair_sub_right (f g h : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    pairing μ f (g - h) = pairing μ f g - pairing μ f h := by
  unfold pairing
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (hf.integrable_mul hg) (hf.integrable_mul hh)

private theorem pair_smul_right (a : ℝ) (f g : Ω → ℝ) :
    pairing μ f (a • g) = a * pairing μ f g := by
  unfold pairing
  calc
    _ = ∫ ω, a * (f ω * g ω) ∂μ := by congr 1; funext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ = _ := integral_const_mul _ _

private theorem pair_comm (f g : Ω → ℝ) : pairing μ f g = pairing μ g f := by
  unfold pairing
  simp only [mul_comm]

private theorem pair_smul_left (a : ℝ) (f g : Ω → ℝ) :
    pairing μ (a • f) g = a * pairing μ f g := by
  rw [pair_comm μ (a • f), pair_smul_right, pair_comm μ g]

private theorem pair_add_right (f g h : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    pairing μ f (g + h) = pairing μ f g + pairing μ f h := by
  unfold pairing
  simp only [Pi.add_apply, mul_add]
  exact integral_add (hf.integrable_mul hg) (hf.integrable_mul hh)

/-- The mean partialling-out score for candidate outcome and treatment regressions. -/
noncomputable def populationScore (Y D l m : Ω → ℝ) (θ : ℝ) : ℝ :=
  pairing μ (D - m) (Y - l - θ • (D - m))

/-- The structural residual and the treatment residual determine the score at the
population regressions. -/
theorem populationScore_oracle_eq (Y D l m ε : Ω → ℝ) (θ₀ : ℝ)
    (hModel : Y - l = θ₀ • (D - m) + ε)
    (hD : MemLp (D - m) 2 μ) (hε : MemLp ε 2 μ)
    (hOrth : pairing μ (D - m) ε = 0) (θ : ℝ) :
    populationScore μ Y D l m θ = (θ₀ - θ) * pairing μ (D - m) (D - m) := by
  unfold populationScore
  rw [hModel, pair_sub_right μ _ _ _ hD ((hD.const_smul θ₀).add hε) (hD.const_smul θ),
    pair_add_right μ _ _ _ hD (hD.const_smul θ₀) hε, hOrth, add_zero,
    pair_smul_right, pair_smul_right]
  ring

/-- Positive residual treatment variation identifies the coefficient as the unique
zero of the observable oracle moment. -/
theorem populationScore_eq_zero_iff (Y D l m ε : Ω → ℝ) (θ₀ : ℝ)
    (hModel : Y - l = θ₀ • (D - m) + ε)
    (hD : MemLp (D - m) 2 μ) (hε : MemLp ε 2 μ)
    (hOrth : pairing μ (D - m) ε = 0) (hPos : 0 < pairing μ (D - m) (D - m))
    (θ : ℝ) : populationScore μ Y D l m θ = 0 ↔ θ = θ₀ := by
  rw [populationScore_oracle_eq μ Y D l m ε θ₀ hModel hD hε hOrth,
    mul_eq_zero, or_iff_left hPos.ne', sub_eq_zero, eq_comm]

/-- Exact nuisance remainder. The conditional-mean restrictions enter as
orthogonality to the regression errors. -/
theorem bias_eq (v ε dl dm : Ω → ℝ) (θ : ℝ)
    (hv : MemLp v 2 μ) (he : MemLp ε 2 μ) (hl : MemLp dl 2 μ) (hm : MemLp dm 2 μ)
    (hve : pairing μ v ε = 0) (hvl : pairing μ v dl = 0)
    (hvm : pairing μ v dm = 0) (hme : pairing μ dm ε = 0) :
    pairing μ (v - dm) (ε - dl + θ • dm) =
      pairing μ dm dl - θ * pairing μ dm dm := by
  rw [pair_add_right μ _ _ _ (hv.sub hm) (he.sub hl) (hm.const_smul θ),
    pair_sub_right μ _ _ _ (hv.sub hm) he hl, pair_smul_right,
    pair_sub_left μ _ _ _ hv hm he, pair_sub_left μ _ _ _ hv hm hl,
    pair_sub_left μ _ _ _ hv hm hm, hve, hvl, hvm, hme]
  ring

/-- Conditional centering gives the bias formula for covariate-measurable
regression directions. The oracle residual score moment supplies the structural
orthogonality condition. -/
theorem bias_eq_of_condExp [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (v ε dl dm : Ω → ℝ) (θ : ℝ)
    (hv : MemLp v 2 μ) (he : MemLp ε 2 μ) (hl : MemLp dl 2 μ) (hhm : MemLp dm 2 μ)
    (hlMeas : StronglyMeasurable[m] dl) (hmMeas : StronglyMeasurable[m] dm)
    (hvZero : μ[v | m] =ᵐ[μ] 0) (heZero : μ[ε | m] =ᵐ[μ] 0)
    (hve : @pairing Ω mΩ μ v ε = 0) :
    @pairing Ω mΩ μ (v - dm) (ε - dl + θ • dm) =
      @pairing Ω mΩ μ dm dl - θ * @pairing Ω mΩ μ dm dm := by
  let _ : MeasurableSpace Ω := mΩ
  exact bias_eq μ v ε dl dm θ hv he hl hhm hve
    ((pair_comm μ v dl).trans (pairing_eq_zero_of_condExp μ hm v dl hv hl hlMeas hvZero))
    ((pair_comm μ v dm).trans (pairing_eq_zero_of_condExp μ hm v dm hv hhm hmMeas hvZero))
    (pairing_eq_zero_of_condExp μ hm ε dm he hhm hmMeas heZero)

/-- Cauchy–Schwarz bounds the magnitude of the two nuisance products. -/
theorem abs_pairing_le (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |pairing μ f g| ≤ Real.sqrt (pairing μ f f) * Real.sqrt (pairing μ g g) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) Real.HolderConjugate.two_two
    (htwo ▸ hf) (htwo ▸ hg)
  unfold pairing
  have hAbs : |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (μ := μ) (fun ω => f ω * g ω))
  refine hAbs.trans ?_
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at h
  simpa only [Real.sqrt_eq_rpow, Real.norm_eq_abs, pow_two] using h

/-- The partially linear product-rate bound separates the cross error from
the squared treatment-regression error. -/
theorem abs_bias_le (v ε dl dm : Ω → ℝ) (θ : ℝ)
    (hv : MemLp v 2 μ) (he : MemLp ε 2 μ) (hl : MemLp dl 2 μ) (hm : MemLp dm 2 μ)
    (hve : pairing μ v ε = 0) (hvl : pairing μ v dl = 0)
    (hvm : pairing μ v dm = 0) (hme : pairing μ dm ε = 0) :
    |pairing μ (v - dm) (ε - dl + θ • dm)| ≤
      Real.sqrt (pairing μ dm dm) * Real.sqrt (pairing μ dl dl) +
        |θ| * pairing μ dm dm := by
  rw [bias_eq μ v ε dl dm θ hv he hl hm hve hvl hvm hme]
  have hr : 0 ≤ pairing μ dm dm := integral_nonneg fun _ => mul_self_nonneg _
  calc
    _ ≤ |pairing μ dm dl| + |θ * pairing μ dm dm| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hr]
      exact add_le_add (abs_pairing_le μ dm dl hm hl) le_rfl

/-- The score mean has a quadratic path remainder and a zero derivative at the oracle. -/
theorem bias_path_deriv_zero (v ε dl dm : Ω → ℝ) (θ : ℝ)
    (hv : MemLp v 2 μ) (he : MemLp ε 2 μ) (hl : MemLp dl 2 μ) (hm : MemLp dm 2 μ)
    (hve : pairing μ v ε = 0) (hvl : pairing μ v dl = 0)
    (hvm : pairing μ v dm = 0) (hme : pairing μ dm ε = 0) :
    HasDerivAt (fun t : ℝ => pairing μ (v - t • dm) (ε - t • dl + θ • (t • dm))) 0 0 := by
  have hPath (t : ℝ) : pairing μ (v - t • dm) (ε - t • dl + θ • (t • dm)) =
      t ^ 2 * (pairing μ dm dl - θ * pairing μ dm dm) := by
    rw [bias_eq μ v ε _ _ θ hv he (hl.const_smul t) (hm.const_smul t) hve
      (by rw [pair_smul_right, hvl, mul_zero]) (by rw [pair_smul_right, hvm, mul_zero])
      (by rw [pair_smul_left, hme, mul_zero]), pair_smul_left, pair_smul_right,
      pair_smul_left, pair_smul_right]
    ring
  simp_rw [hPath]
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
    (pairing μ dm dl - θ * pairing μ dm dm)

end Econometrics.Estimation.PartiallyLinear
