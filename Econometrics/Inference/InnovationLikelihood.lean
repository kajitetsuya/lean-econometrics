module

public import Econometrics.Statistics.Sampling.Kalman
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Likelihood of two serial Gaussian measurements

Use a Gaussian innovation update and
integrate out the prediction error to obtain a density in observation coordinates.
The transition coefficient indexes the family and may be unknown.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace Econometrics.Statistics.ScalarKalman

private theorem shifted_product (m b k : ℝ) (v w : NNReal) (hv : v ≠ 0) (hw : w ≠ 0) :
    ((gaussianReal b w).prod (gaussianReal m v)).map
        (fun z => (z.2, z.1 + k * z.2)) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun y => gaussianPDF m v y.1 * gaussianPDF (b + k * y.1) w y.2) := by
  let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.2, z.1 + k * z.2)
  let f : ℝ × ℝ → ℝ≥0∞ := fun y => gaussianPDF m v y.1 * gaussianPDF (b + k*y.1) w y.2
  have ht : Measurable T := by unfold T; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  change ((gaussianReal b w).prod (gaussianReal m v)).map T =
    ((volume : Measure ℝ).prod volume).withDensity f
  ext s hs
  rw [Measure.map_apply ht hs, Measure.prod_apply_symm (ht hs),
    gaussianReal_of_var_ne_zero m hv,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hf.indicator hs).aemeasurable]
  refine lintegral_congr fun y => ?_
  let A := (fun z : ℝ => (y,z)) ⁻¹' s
  have hm : MeasurableSet A := (measurable_const.prodMk measurable_id) hs
  have ha : Measurable (fun z : ℝ => z + k*y) := by fun_prop
  change gaussianPDF m v y * (gaussianReal b w) ((fun z => z + k*y) ⁻¹' A) = _
  rw [← Measure.map_apply ha hm, gaussianReal_map_add_const, gaussianReal_of_var_ne_zero _ hw,
    withDensity_apply _ hm, ← lintegral_indicator hm, ← lintegral_const_mul' _ _ gaussianPDF_ne_top]
  refine lintegral_congr fun z => ?_
  by_cases h : (y,z) ∈ s <;> simp [A,f,h, Set.indicator]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → ℝ}

private theorem swapped_update (h : HasGaussianLaw (fun ω => (Z ω,Y ω)) P)
    (hv : Var[Y; P] ≠ 0) :
    P.map (fun ω => (Y ω,Z ω)) =
      ((gaussianReal (P[Z] - gain P Z Y * P[Y]) (updatedVariance P Z Y).toNNReal).prod
        (gaussianReal P[Y] (Var[Y; P]).toNNReal)).map
          (fun z => (z.2, z.1 + gain P Z Y * z.2)) := by
  have hs : Measurable (Prod.swap : ℝ × ℝ → ℝ × ℝ) := measurable_swap
  have he : P.map (fun ω => (Y ω,Z ω)) =
      (P.map (fun ω => (Z ω,Y ω))).map Prod.swap :=
    (hs.aemeasurable.map_map_of_aemeasurable h.aemeasurable).symm
  rw [he, gaussian_update_joint h hv, h.snd.map_eq_gaussianReal,
    Measure.map_map hs (by fun_prop)]
  rfl

/-- The first density is the marginal of Y. The second is the Gaussian
prediction of Z given Y with the Schur complement variance. Derived from ScalarKalman.gaussian_update_joint. -/
theorem innovation_pair_density (h : HasGaussianLaw (fun ω => (Z ω,Y ω)) P)
    (hv : Var[Y; P] ≠ 0) (hw : 0 < updatedVariance P Z Y) :
    P.map (fun ω => (Y ω,Z ω)) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun z => gaussianPDF P[Y] (Var[Y; P]).toNNReal z.1 *
          gaussianPDF (estimate P Z Y z.1) (updatedVariance P Z Y).toNNReal z.2) := by
  have hv' : (Var[Y; P]).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg Y P) (Ne.symm hv))).ne'
  have hw' := (Real.toNNReal_pos.mpr hw).ne'
  rw [swapped_update h hv, shifted_product _ _ _ _ _ hv' hw']
  apply congrArg (Measure.withDensity ((volume : Measure ℝ).prod volume))
  funext z
  rw [show estimate P Z Y z.1 = P[Z] - gain P Z Y * P[Y] + gain P Z Y * z.1 by
    unfold estimate; ring]

/-- The likelihood for the unknown transition coefficient a in.
The initial state has mean m and variance p. The first loading is c, with
noise variance r. The second measurement has loading one on the next state,
with total fresh disturbance variance q. -/
noncomputable def innovationLikelihood (m c : ℝ) (p r q : NNReal)
    (a : ℝ) (y : ℝ × ℝ) : ℝ≥0∞ :=
  let v := c^2 * (p:ℝ) + r
  gaussianPDF (c*m) v.toNNReal y.1 *
    gaussianPDF (a*m + a*(c*p)/v * (y.1-c*m))
      (a^2 * p * r / v + q).toNNReal y.2

/-- Joint parameter-data measurability, for subsequent prior mixing. -/
theorem measurable_innovationLikelihood (m c : ℝ) (p r q : NNReal) :
    Measurable (Function.uncurry (innovationLikelihood m c p r q)) := by
  unfold Function.uncurry innovationLikelihood
  fun_prop

variable {X V W : Ω → ℝ} {m : ℝ} {p r q : NNReal}

private theorem serial_gaussian (c a : ℝ) (hx : HasLaw X (gaussianReal m p) P)
    (hv : HasLaw V (gaussianReal 0 r) P) (hw : HasLaw W (gaussianReal 0 q) P)
    (hi : X ⟂ᵢ[P] V) (hj : (fun ω => (X ω,c * X ω + V ω)) ⟂ᵢ[P] W) :
    HasGaussianLaw (fun ω => (a * X ω + W ω, c * X ω + V ω)) P := by
  have h := (measurement_gaussian (c := c) hx hv hi).1
  let F := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let G := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp F
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp F
  let L := (a • x + G).prod y
  simpa [L,x,y,F,G,smul_eq_mul] using
    (hj.hasGaussianLaw h hw.hasGaussianLaw).map_fun L

/-- Two observations sharing a latent Gaussian state. Independent fresh W
may collect transition and second measurement shocks. Their separate
variances cannot be recovered from this experiment. Uses ScalarKalman.measurement_moments at both dates. -/
theorem serial_innovation_likelihood (c a : ℝ) (hx : HasLaw X (gaussianReal m p) P)
    (hv : HasLaw V (gaussianReal 0 r) P) (hw : HasLaw W (gaussianReal 0 q) P)
    (hi : X ⟂ᵢ[P] V) (hj : (fun ω => (X ω,c * X ω + V ω)) ⟂ᵢ[P] W)
    (hr : 0 < r) (hq : 0 < q) :
    P.map (fun ω => (c * X ω + V ω, a * X ω + W ω)) =
      ((volume : Measure ℝ).prod volume).withDensity (innovationLikelihood m c p r q a) := by
  let y := fun ω => c * X ω + V ω
  let z := fun ω => a * X ω + W ω
  have hy := (measurement_gaussian (c := c) hx hv hi).2.hasGaussianLaw
  have hXW : X ⟂ᵢ[P] W := hj.comp measurable_fst measurable_id
  have hYW : y ⟂ᵢ[P] W := hj.comp measurable_snd measurable_id
  obtain ⟨hym, hyv, hxy⟩ := measurement_moments (c := c) hx hv hi
  obtain ⟨hzm, hzv, _⟩ := measurement_moments (c := a) hx hw hXW
  have hzY : cov[z,y; P] = a * (c * p) := by
    have hX := hx.hasGaussianLaw.memLp_two
    have hW := hw.hasGaussianLaw.memLp_two
    change cov[(fun ω => a * X ω) + W,y; P] = _
    rw [covariance_add_left (hX.const_mul a) hW hy.memLp_two, covariance_const_mul_left,
      hYW.symm.covariance_eq_zero hW hy.memLp_two, add_zero, hxy]
  have hpos : 0 < c^2 * (p:ℝ) + r := by positivity
  have hVar : Var[y; P] ≠ 0 := by unfold y; rw [hyv]; exact hpos.ne'
  have hpost : updatedVariance P z y = a^2 * p * r / (c^2 * (p:ℝ) + r) + q := by
    unfold updatedVariance
    rw [hzY, hyv, hzv]
    field_simp
    ring
  have hpost' : 0 < updatedVariance P z y := by rw [hpost]; positivity
  rw [innovation_pair_density (serial_gaussian c a hx hv hw hi hj) hVar hpost']
  apply congrArg (Measure.withDensity ((volume : Measure ℝ).prod volume))
  funext t
  unfold innovationLikelihood estimate gain
  unfold z y at hpost hzY
  rw [hym, hzm, hpost, hzY, hyv]

end Econometrics.Statistics.ScalarKalman

