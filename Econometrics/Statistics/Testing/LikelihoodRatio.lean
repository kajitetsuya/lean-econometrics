module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Econometrics.Statistics.Sampling.GaussianProjection
public import Econometrics.Statistics.Testing.AsymptoticCoverage
public import Econometrics.Statistics.Testing.Inversion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Optimized local likelihood ratios -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

namespace Econometrics.Statistics

/-- The rank-one chi-square law is the square of one standard normal. -/
theorem centralChiSquare_one :
    centralChiSquare 1 = (gaussianReal 0 1).map (fun x ↦ x ^ 2) := by
  have h : sumSquares (ι := Fin 1) = (fun x : ℝ ↦ x ^ 2) ∘ (fun z : Fin 1 → ℝ ↦ z 0) := by
    funext z
    simp [sumSquares]
  rw [centralChiSquare, h, ← Measure.map_map (g := fun x : ℝ ↦ x ^ 2)
    (f := fun z : Fin 1 → ℝ ↦ z 0) (by fun_prop) (measurable_pi_apply 0),
    standardNormalPi, Measure.pi_map_eval]
  simp

/-- A positive cutoff is a continuity point of the rank-one limit. -/
theorem centralChiSquare_one_noAtom {c : ℝ} (hc : 0 < c) :
    centralChiSquare 1 {c} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by simp)
  rw [centralChiSquare_one, Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  refine measure_mono_null (t := {Real.sqrt c, -Real.sqrt c}) ?_
    (((Set.finite_singleton (-Real.sqrt c)).insert (Real.sqrt c)).measure_zero _)
  intro x hx
  have h : x ^ 2 = (Real.sqrt c) ^ 2 := (Set.mem_singleton_iff.1 hx).trans
    (Real.sq_sqrt hc.le).symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 h).elim (fun h' ↦ by simp [h']) (fun h' ↦ by simp [h'])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A local log likelihood contrast in information-normalized coordinates, doubled
so that optimized differences have the likelihood ratio statistic's scale. -/
noncomputable def localQuadratic (z h : E) : ℝ := 2 * ⟪z, h⟫ - ‖h‖ ^ 2

theorem localQuadratic_eq_normSq_sub (z h : E) :
    localQuadratic z h = ‖z‖ ^ 2 - ‖z - h‖ ^ 2 := by
  rw [localQuadratic, norm_sub_sq_real]
  ring

theorem abs_localQuadratic_sub_le (z h k : E) :
    |localQuadratic z h - localQuadratic z k| ≤
      (‖z - h‖ + ‖z - k‖) * ‖h - k‖ := by
  rw [localQuadratic_eq_normSq_sub, localQuadratic_eq_normSq_sub]
  rw [show ‖z‖ ^ 2 - ‖z - h‖ ^ 2 - (‖z‖ ^ 2 - ‖z - k‖ ^ 2) =
    (‖z - k‖ + ‖z - h‖) * (‖z - k‖ - ‖z - h‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), add_comm ‖z - k‖]
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  convert abs_norm_sub_norm_le (z - k) (z - h) using 1
  congr 1
  abel

section Projection

variable (U : Submodule ℝ E) [U.HasOrthogonalProjection]

theorem localQuadratic_projection (z : E) :
    localQuadratic z (U.starProjection z) = ‖U.orthogonalProjectionOnto z‖ ^ 2 := by
  have hi := U.starProjection_inner_eq_zero z (U.starProjection z) (U.starProjection_apply_mem z)
  rw [inner_sub_left, sub_eq_zero] at hi
  change localQuadratic z (U.starProjection z) = ‖U.starProjection z‖ ^ 2
  rw [localQuadratic, hi, real_inner_self_eq_norm_sq]
  ring

theorem localQuadratic_le_projection (z : E) (h : E) (hh : h ∈ U) :
    localQuadratic z h ≤ ‖U.orthogonalProjectionOnto z‖ ^ 2 := by
  have hi := U.starProjection_inner_eq_zero z h hh
  rw [inner_sub_left, sub_eq_zero] at hi
  calc
    localQuadratic z h = localQuadratic (U.starProjection z) h := by rw [localQuadratic, localQuadratic, hi]
    _ = ‖U.starProjection z‖ ^ 2 - ‖U.starProjection z - h‖ ^ 2 :=
      localQuadratic_eq_normSq_sub _ _
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- A fitted doubled likelihood contrast is within the likelihood error and the
two tangent approximation errors of the maximized local quadratic. The upper
comparison uses an approximation to the fitted point in the tangent space. The
lower comparison uses a feasible point near the tangent quadratic optimizer. -/
theorem optimizedLocalLikelihood_error (z fit feasible tangent : E)
    (L : E → ℝ) (u a b : ℝ)
    (hfit : L feasible ≤ L fit)
    (hfitUniform : |L fit - localQuadratic z fit| ≤ u)
    (hfeasibleUniform : |L feasible - localQuadratic z feasible| ≤ u)
    (htangent : tangent ∈ U)
    (hfitApproximated : |localQuadratic z fit - localQuadratic z tangent| ≤ a)
    (hprojectionApproximated :
      |localQuadratic z feasible - localQuadratic z (U.starProjection z)| ≤ b) :
    |L fit - ‖U.orthogonalProjectionOnto z‖ ^ 2| ≤ u + max a b := by
  have hu := abs_le.mp hfitUniform
  have hv := abs_le.mp hfeasibleUniform
  have ha := abs_le.mp hfitApproximated
  have hb := abs_le.mp hprojectionApproximated
  have hproj := localQuadratic_projection U z
  have ht := localQuadratic_le_projection U z tangent htangent
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [le_max_right a b]
  · linarith [le_max_left a b]

/-- For exactly linear tangents the fitted point itself supplies the tangent
comparison, and the lifted projected score supplies the feasible comparison. -/
theorem optimizedLocalLikelihood_error_exact (z fit : E)
    (L : E → ℝ) (u : ℝ)
    (hfit : L (U.starProjection z) ≤ L fit)
    (hfitUniform : |L fit - localQuadratic z fit| ≤ u)
    (hprojUniform : |L (U.starProjection z) -
      localQuadratic z (U.starProjection z)| ≤ u) (hmem : fit ∈ U) :
    |L fit - ‖U.orthogonalProjectionOnto z‖ ^ 2| ≤ u := by
  simpa using optimizedLocalLikelihood_error U z fit (U.starProjection z) fit L u 0 0
    hfit hfitUniform hprojUniform hmem (by simp) (by simp)

end Projection

section Nested

variable {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
  [(Uᗮ ⊓ V).HasOrthogonalProjection]

theorem starProjection_relativeOrthogonal (hUV : U ≤ V) (z : E) :
    (Uᗮ ⊓ V).starProjection z = V.starProjection z - U.starProjection z := by
  have hp : U.starProjection (V.starProjection z) = U.starProjection z := by
    exact congrArg (fun y : U ↦ (y : E))
      (Submodule.orthogonalProjectionOnto_starProjection_of_le hUV z)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨?_, V.sub_mem (V.starProjection_apply_mem z) (hUV (U.starProjection_apply_mem z))⟩
    rw [← hp]
    exact U.sub_starProjection_mem_orthogonal _
  · intro w hw
    have h₁ := V.starProjection_inner_eq_zero z w hw.2
    have h₂ : ⟪U.starProjection z, w⟫ = 0 :=
      hw.1 (U.starProjection z) (U.starProjection_apply_mem z)
    simp only [inner_sub_left] at h₁ ⊢
    linarith

/-- The difference of the optimized quadratics for nested tangents is the squared norm
of the score projected onto their relative orthogonal complement. -/
theorem nestedProjection_normSq_sub (hUV : U ≤ V) (z : E) :
    ‖V.orthogonalProjectionOnto z‖ ^ 2 - ‖U.orthogonalProjectionOnto z‖ ^ 2 =
      ‖(Uᗮ ⊓ V).orthogonalProjectionOnto z‖ ^ 2 := by
  change ‖V.starProjection z‖ ^ 2 - ‖U.starProjection z‖ ^ 2 =
    ‖(Uᗮ ⊓ V).starProjection z‖ ^ 2
  rw [starProjection_relativeOrthogonal hUV]
  have hp : U.starProjection (V.starProjection z) = U.starProjection z := by
    exact congrArg (fun y : U ↦ (y : E))
      (Submodule.orthogonalProjectionOnto_starProjection_of_le hUV z)
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection (V.starProjection z) U
  rw [U.starProjection_orthogonal_val, hp] at he
  linarith

end Nested

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A local likelihood comparison tracks two feasible points and one approximating
tangent. The good events localize both the fit and the feasible comparison inside
the balls on which the quadratic remainder bound holds. -/
structure LocalLikelihoodOptimization (P : Measure Ω) (L : ℕ → Ω → E → ℝ)
    (score fit : ℕ → Ω → E) (U : Submodule ℝ E) [U.HasOrthogonalProjection] where
  good : ℕ → Set Ω
  radius : ℕ → ℝ
  approximate : ℕ → Ω → E
  feasible : ℕ → Ω → E
  uniformError : ℕ → Ω → ℝ
  upperError : ℕ → Ω → ℝ
  lowerError : ℕ → Ω → ℝ
  good_probability : Tendsto (fun n ↦ P ((good n)ᶜ)) atTop (𝓝 0)
  localization : ∀ n z, z ∈ good n →
    ‖fit n z‖ ≤ radius n ∧ ‖feasible n z‖ ≤ radius n
  maximality : ∀ n z, z ∈ good n → L n z (feasible n z) ≤ L n z (fit n z)
  uniform_quadratic : ∀ n z h, z ∈ good n → ‖h‖ ≤ radius n →
    |L n z h - localQuadratic (score n z) h| ≤ uniformError n z
  uniform_error_small : TendstoInMeasure P uniformError atTop (fun _ ↦ 0)
  approximate_mem : ∀ n z, z ∈ good n → approximate n z ∈ U
  upper_approximation : ∀ n z, z ∈ good n →
    |localQuadratic (score n z) (fit n z) - localQuadratic (score n z) (approximate n z)|
      ≤ upperError n z
  lower_approximation : ∀ n z, z ∈ good n →
    |localQuadratic (score n z) (feasible n z) -
      localQuadratic (score n z) (U.starProjection (score n z))| ≤ lowerError n z
  upper_error_small : TendstoInMeasure P upperError atTop (fun _ ↦ 0)
  lower_error_small : TendstoInMeasure P lowerError atTop (fun _ ↦ 0)

/-- A localized optimum inherits the projected score's squared norm. -/
theorem LocalLikelihoodOptimization.tendsto_optimized_error
    {L : ℕ → Ω → E → ℝ} {score fit : ℕ → Ω → E} {U : Submodule ℝ E}
    [U.HasOrthogonalProjection] (H : LocalLikelihoodOptimization P L score fit U) :
    TendstoInMeasure P (fun n z ↦ L n z (fit n z) - ‖U.orthogonalProjectionOnto (score n z)‖ ^ 2)
      atTop (fun _ ↦ 0) := by
  have hE := tendstoInMeasure_continuousAt_const
    (f := fun p : ℝ × (ℝ × ℝ) ↦ p.1 + max p.2.1 p.2.2)
    (tendstoInMeasure_prod_const H.uniform_error_small
      (tendstoInMeasure_prod_const H.upper_error_small H.lower_error_small)) (by fun_prop)
  simp only [max_self, add_zero] at hE
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have ht := (tendstoInMeasure_iff_norm.1 hE ε hε).add H.good_probability
  simp only [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun n ↦ ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro z hz
  by_cases hg : z ∈ H.good n
  · left
    have hl := H.localization n z hg
    have h := optimizedLocalLikelihood_error U (score n z) (fit n z) (H.feasible n z)
      (H.approximate n z) (L n z) _ _ _
      (H.maximality n z hg) (H.uniform_quadratic n z (fit n z) hg hl.1)
      (H.uniform_quadratic n z (H.feasible n z) hg hl.2) (H.approximate_mem n z hg)
      (H.upper_approximation n z hg) (H.lower_approximation n z hg)
    simp only [sub_zero, Real.norm_eq_abs] at hz ⊢
    exact hz.trans (h.trans (le_abs_self _))
  · exact Or.inr hg

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P]

/-- The Wilks transfer theorem separates the two optimizer approximations from the
Gaussian score limit. The output is the law of the actual fitted likelihood difference. -/
theorem maximizedLikelihoodRatio_chiSquare
    {L : ℕ → Ω → E → ℝ} {score fit₀ fit₁ : ℕ → Ω → E} {U V : Submodule ℝ E}
    (hUV : U ≤ V)
    (h₀ : LocalLikelihoodOptimization P L score fit₀ U)
    (h₁ : LocalLikelihoodOptimization P L score fit₁ V)
    (hscore : TendstoInDistribution score atTop id (fun _ ↦ P) (stdGaussian E))
    (hm : ∀ n, AEMeasurable (fun z ↦ L n z (fit₁ n z) - L n z (fit₀ n z)) P) :
    TendstoInDistribution (fun n z ↦ L n z (fit₁ n z) - L n z (fit₀ n z))
      atTop id (fun _ ↦ P)
      (centralChiSquare (Module.finrank ℝ ↥(Uᗮ ⊓ V))) := by
  let q : E → ℝ := fun z ↦ ‖(Uᗮ ⊓ V).orthogonalProjectionOnto z‖ ^ 2
  have hq : Continuous q := (Uᗮ ⊓ V).orthogonalProjectionOnto.continuous.norm.pow 2
  have hgauss := hscore.continuous_comp hq
  have hchi : (stdGaussian E).map q =
      centralChiSquare (Module.finrank ℝ ↥(Uᗮ ⊓ V)) :=
    map_normSq_projection_stdGaussian (Uᗮ ⊓ V)
  have hproj : TendstoInDistribution (fun n z ↦ q (score n z)) atTop id (fun _ ↦ P)
      (centralChiSquare (Module.finrank ℝ ↥(Uᗮ ⊓ V))) := by
    refine ⟨hgauss.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have ht := hgauss.tendsto
    have hp : (⟨(stdGaussian E).map (q ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(centralChiSquare (Module.finrank ℝ ↥(Uᗮ ⊓ V))).map id, inferInstance⟩ := by
      apply Subtype.ext
      exact hchi.trans Measure.map_id.symm
    rw [hp] at ht
    exact ht
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hproj ?_ hm
  have hdiff := tendstoInMeasure_continuousAt_const
    (f := fun p : ℝ × ℝ ↦ p.1 - p.2)
    (tendstoInMeasure_prod_const h₁.tendsto_optimized_error h₀.tendsto_optimized_error) (by fun_prop)
  simp only [sub_zero] at hdiff
  refine hdiff.congr_left fun n ↦ Eventually.of_forall fun z ↦ ?_
  change (L n z (fit₁ n z) - ‖V.orthogonalProjectionOnto (score n z)‖ ^ 2) -
    (L n z (fit₀ n z) - ‖U.orthogonalProjectionOnto (score n z)‖ ^ 2) =
      L n z (fit₁ n z) - L n z (fit₀ n z) - q (score n z)
  dsimp only [q]
  rw [← nestedProjection_normSq_sub hUV]
  ring

end Stochastic

end Econometrics.Statistics
