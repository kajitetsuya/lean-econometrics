module

public import Econometrics.Inference.BinaryLogit
public import Econometrics.Estimation.GMMEfficiency
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Finite-support logit information and fitted coefficient limits -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Estimation Econometrics.Estimation.BinaryLogit
open Econometrics.Estimation.GMM Econometrics.Statistics
open scoped BigOperators Topology Matrix Matrix.Norms.Elementwise ProbabilityTheory NNReal RealInnerProductSpace

namespace Econometrics.Inference.FiniteLogit

variable {X K : Type*} [Fintype X] [Fintype K]

def index (features : X → K → ℝ) (θ : K → ℝ) (x : X) : ℝ := features x ⬝ᵥ θ

def outcome (b : Bool) : ℝ := if b then 1 else 0

/-- Individual negative score of the observation likelihood. -/
noncomputable def moment (features : X → K → ℝ) (θ : K → ℝ) (z : X × Bool) : K → ℝ :=
  fun j => (logistic (index features θ z.1) - outcome z.2) * features z.1 j

noncomputable def sampleMoment (features : X → K → ℝ) (p : X × Bool → ℝ)
    (θ : K → ℝ) : K → ℝ :=
  fun j => ∑ z, p z * moment features θ z j

noncomputable def designMass (p : X × Bool → ℝ) (x : X) : ℝ := ∑ b, p (x,b)

noncomputable def information (features : X → K → ℝ) (weight : X → ℝ) (θ : K → ℝ) :
    Matrix K K ℝ := Matrix.of fun j k => ∑ x, weight x *
      (logistic (index features θ x) * (1 - logistic (index features θ x))) *
      features x j * features x k

noncomputable def secant (features : X → K → ℝ) (weight : X → ℝ)
    (θ₀ θ : K → ℝ) : Matrix K K ℝ := Matrix.of fun j k =>
  ∑ x, weight x * dslope logistic (index features θ₀ x) (index features θ x) *
    features x j * features x k

omit [Fintype X] in
theorem index_sub (features : X → K → ℝ) (a b : K → ℝ) (x : X) :
    index features (a-b) x = index features a x - index features b x := by
  simp [index, dotProduct_sub]

omit [Fintype X] in
theorem designMass_modelCell (features : X → K → ℝ) (w : X → ℝ) (θ : K → ℝ) :
    designMass (modelCell w (index features) θ) = w := by
  funext x
  simp [designMass,modelCell]
  ring

theorem sampleMoment_sub (features : X → K → ℝ) (p : X × Bool → ℝ) (θ₀ θ : K → ℝ) :
    sampleMoment features p θ =
      sampleMoment features p θ₀ + secant features (designMass p) θ₀ θ *ᵥ (θ-θ₀) := by
  funext j
  simp only [Pi.add_apply]
  rw [← sub_eq_iff_eq_add']
  simp only [sampleMoment,Matrix.mulVec,dotProduct,secant,Matrix.of_apply]
  rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset X))]
  apply Finset.sum_congr rfl
  intro x _
  let a := index features θ₀ x
  let b := index features θ x
  change (∑ t, (p (x,t) * moment features θ (x,t) j -
      p (x,t) * moment features θ₀ (x,t) j)) =
    ∑ k, designMass p x * dslope logistic a b * features x j * features x k * (θ k-θ₀ k)
  have hl (t : Bool) : p (x,t) * moment features θ (x,t) j -
      p (x,t) * moment features θ₀ (x,t) j = p (x,t) * ((logistic b-logistic a)*features x j) := by
    simp only [moment,a,b]
    ring
  simp_rw [hl, ← Finset.sum_mul]
  have hr (k : K) : designMass p x * dslope logistic a b * features x j * features x k * (θ k-θ₀ k) =
      (designMass p x * features x j * dslope logistic a b) * (features x k * (θ k-θ₀ k)) := by ring
  simp_rw [hr, ← Finset.mul_sum]
  change designMass p x * ((logistic b-logistic a)*features x j) =
    (designMass p x*features x j*dslope logistic a b)*index features (θ-θ₀) x
  rw [index_sub]
  have h := sub_smul_dslope logistic a b
  rw [smul_eq_mul] at h
  change designMass p x * ((logistic b-logistic a)*features x j) =
    (designMass p x*features x j*dslope logistic a b)*(b-a)
  rw [← h]
  ring

theorem information_quad (features : X → K → ℝ) (mass : X → ℝ) (θ v : K → ℝ) :
    v ⬝ᵥ ((information features mass θ) *ᵥ v) =
      ∑ x, mass x * (logistic (index features θ x) * (1-logistic (index features θ x))) *
        (index features v x)^2 := by
  let w (x : X) := mass x * (logistic (index features θ x) * (1-logistic (index features θ x)))
  let f (x : X) (j : K) := features x j * v j
  have hEntry (j k : K) : v k * information features mass θ k j * v j =
      ∑ x, w x * f x j * f x k := by
    simp only [information,Matrix.of_apply]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by unfold w f; ring
  rw [Matrix.dot_mulVec_eq_sum_sum]
  simp only [hEntry]
  calc
    (∑ j, ∑ k, ∑ x, w x * f x j * f x k) = ∑ j, ∑ x, ∑ k, w x * f x j * f x k := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ j, ∑ k, w x * f x j * f x k := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [← Finset.mul_sum, ← Finset.sum_mul, index, dotProduct, w, f, pow_two]
      ring

theorem information_posDef (features : X → K → ℝ) (mass : X → ℝ) (hm : ∀ x, 0 < mass x)
    (hSpan : Function.Injective (index features)) (θ : K → ℝ) :
    (information features mass θ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext j k
    simp only [information,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro v hv
    rw [show star v = v from rfl, information_quad]
    refine information_pos mass _ _ hm (fun _ => logistic_pos _) (fun _ => logistic_lt_one _) ?_
    by_contra! hz
    have he : index features v = index features 0 := by
      funext x
      rw [hz x]
      simp [index]
    exact hv (hSpan he)

/-- Directional derivative of the average log likelihood. The sign is negative
because the estimating moment is the gradient of the negative log likelihood. -/
theorem hasDerivAt_sampleCriterion (features : X → K → ℝ) (p : X × Bool → ℝ)
    (θ v : K → ℝ) :
    HasDerivAt (fun t : ℝ => cellCriterion (index features) p (θ+t • v))
      (-(sampleMoment features p θ ⬝ᵥ v)) (0 : ℝ) := by
  have hind (x : X) (t : ℝ) :
      index features (θ+t • v) x = index features θ x + t * index features v x := by
    simp [index,dotProduct_add,dotProduct_smul]
  have hEach (z : X × Bool) : HasDerivAt
      (fun t : ℝ => p z * cellLog (index features) (θ+t • v) z)
      (p z * ((outcome z.2 - logistic (index features θ z.1)) * index features v z.1)) (0 : ℝ) := by
    have hl : HasDerivAt (fun t : ℝ => index features θ z.1 + t * index features v z.1)
        (index features v z.1) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (index features θ z.1)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (index features v z.1)) using 1
      · rfl
      · simp
    have h := (hasDerivAt_criterion (outcome z.2) (index features θ z.1)).comp_of_eq
      (x := (0 : ℝ)) hl (by simp)
    simpa only [cellLog,Function.comp_def,outcome,hind] using h.const_mul (p z)
  have h := HasDerivAt.sum (u := Finset.univ) (fun z _ => hEach z)
  convert h using 1
  · funext t
    simp only [cellCriterion, Finset.sum_apply]
  · unfold dotProduct sampleMoment
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset (X × Bool))),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [moment,index,dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem sampleMoment_eq_zero_of_interior_max (features : X → K → ℝ)
    (p : X × Bool → ℝ) {C : Set (K → ℝ)} {θ : K → ℝ}
    (hθ : θ ∈ interior C) (hFit : IsMaxOn (cellCriterion (index features) p) C θ) :
    sampleMoment features p θ = 0 := by
  classical
  funext j
  let v : K → ℝ := fun i => if i = j then 1 else 0
  have hc : Continuous (fun t : ℝ => θ+t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => θ+t • v) (𝓝 0) (𝓝 θ) := by
    simpa only [zero_smul,add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hLoc : IsLocalMax (fun t : ℝ => cellCriterion (index features) p (θ+t • v)) (0 : ℝ) := by
    have he := hlim.eventually (isOpen_interior.mem_nhds hθ)
    change ∀ᶠ t : ℝ in 𝓝 0, cellCriterion (index features) p (θ+t • v) ≤
      cellCriterion (index features) p (θ+0 • v)
    filter_upwards [he] with t ht
    have h := hFit (interior_subset ht)
    change cellCriterion (index features) p (θ+t • v) ≤ cellCriterion (index features) p θ at h
    simpa only [zero_smul,add_zero] using h
  have h := hLoc.hasDerivAt_eq_zero (hasDerivAt_sampleCriterion features p θ v)
  simpa [v,dotProduct,Finset.sum_ite] using h

section Sampling

open Econometrics.Inference.BinaryLogit (finiteLogitLaw integral_finiteLogitLaw
  empirical measurable_empirical empirical_tendsto_ae memLp_record cellIndicator cellIndicator_integral)

variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_moment (features : X → K → ℝ) (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hMass : (∑ x, mass x) = 1) (θ : K → ℝ) (j : K) :
    ∫ z, moment features θ z j ∂(finiteLogitLaw mass hm hMass (index features) θ) = 0 := by
  rw [integral_finiteLogitLaw, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro x _
  simp only [Fintype.sum_bool,modelCell,moment,outcome,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem scoreCovariance_eq_information (features : X → K → ℝ) (mass : X → ℝ)
    (hm : ∀ x, 0 ≤ mass x) (hMass : (∑ x, mass x) = 1) (θ : K → ℝ) :
    scoreCovariance (finiteLogitLaw mass hm hMass (index features) θ) (moment features θ) =
      information features mass θ := by
  let P := finiteLogitLaw mass hm hMass (index features) θ
  have hl (j : K) : MemLp (fun z => moment features θ z j) 2 P := memLp_record P _ _
  ext j k
  change cov[fun z => moment features θ z j, fun z => moment features θ z k; P] =
    information features mass θ j k
  rw [covariance_eq_sub (hl j) (hl k), integral_moment features mass hm hMass θ j,
    zero_mul, sub_zero]
  change (∫ z, moment features θ z j * moment features θ z k ∂P) = _
  rw [integral_finiteLogitLaw, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool,modelCell,moment,outcome,ite_true,Bool.false_eq_true,ite_false]
  ring

private theorem projectedMoment_mean (features : X → K → ℝ) (mass : X → ℝ)
    (hm : ∀ x, 0 ≤ mass x) (hMass : (∑ x, mass x) = 1) (θ u : K → ℝ) :
    ∫ z, u ⬝ᵥ moment features θ z ∂(finiteLogitLaw mass hm hMass (index features) θ) = 0 := by
  let P := finiteLogitLaw mass hm hMass (index features) θ
  have hl (i : K) : Integrable (fun z => u i * moment features θ z i) P :=
    ((memLp_record P (fun z => moment features θ z i) 2).integrable (by norm_num)).const_mul _
  simp only [dotProduct]
  rw [integral_finsetSum _ (fun i _ => hl i)]
  simp [P,integral_const_mul,integral_moment]

private theorem projectedMoment_variance (features : X → K → ℝ) (mass : X → ℝ)
    (hm : ∀ x, 0 ≤ mass x) (hMass : (∑ x, mass x) = 1) (θ u : K → ℝ) :
    Var[fun z => u ⬝ᵥ moment features θ z; finiteLogitLaw mass hm hMass (index features) θ] =
      u ⬝ᵥ ((information features mass θ) *ᵥ u) := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
    projectedMoment_mean features mass hm hMass θ u, information_quad]
  simp only [sub_zero]
  rw [integral_finiteLogitLaw, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have he (b : Bool) : u ⬝ᵥ moment features θ (x,b) =
      (logistic (index features θ x) - outcome b) * index features u x := by
    simp only [dotProduct,moment,index,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he,Fintype.sum_bool,modelCell,outcome,ite_true,Bool.false_eq_true,ite_false]
  ring

variable [DecidableEq K]

noncomputable def gaussianLaw (I : Matrix K K ℝ) : Measure (EuclideanSpace ℝ K) :=
  multivariateGaussian 0 I

instance (I : Matrix K K ℝ) : IsProbabilityMeasure (gaussianLaw I) := by
  unfold gaussianLaw
  infer_instance

instance (I : Matrix K K ℝ) : IsGaussian (gaussianLaw I) := by
  unfold gaussianLaw
  infer_instance

theorem gaussianLaw_hasGaussian (I : Matrix K K ℝ) :
    HasGaussianLaw (WithLp.ofLp : EuclideanSpace ℝ K → K → ℝ) (gaussianLaw I) := by
  unfold gaussianLaw
  exact IsGaussian.hasGaussianLaw_id.map_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K => ℝ)).toContinuousLinearMap

theorem gaussianLaw_covariance {I : Matrix K K ℝ} (hI : I.PosSemidef) :
    scoreCovariance (gaussianLaw I) (WithLp.ofLp : EuclideanSpace ℝ K → K → ℝ) = I := by
  ext j k
  exact covariance_eval_multivariateGaussian hI j k

noncomputable def normalizedMoment (W : ℕ → Ω → X × Bool) (features : X → K → ℝ)
    (θ : K → ℝ) (n : ℕ) (ω : Ω) : K → ℝ :=
  fun j => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, moment features θ (W i ω) j

/-- The exact likelihood score has a joint Gaussian limit under the primitive
finite-support logit observation law. -/
theorem normalizedMoment_clt (mass : X → ℝ) (hm : ∀ x, 0 < mass x) (hMass : (∑ x, mass x) = 1)
    (features : X → K → ℝ) (hSpan : Function.Injective (index features)) (θ : K → ℝ)
    (W : ℕ → Ω → X × Bool) (hi : iIndepFun W μ)
    (hLaw : ∀ i, HasLaw (W i) (finiteLogitLaw mass (fun x => (hm x).le) hMass (index features) θ) μ) :
    TendstoInDistribution (normalizedMoment W features θ) atTop
      (WithLp.ofLp : EuclideanSpace ℝ K → K → ℝ) (fun _ => μ)
      (gaussianLaw (information features mass θ)) := by
  let P := finiteLogitLaw mass (fun x => (hm x).le) hMass (index features) θ
  let I := information features mass θ
  let G := gaussianLaw I
  let C := fun n ω => WithLp.toLp 2 (normalizedMoment W features θ n ω)
  have hI : I.PosSemidef := (information_posDef features mass hm hSpan θ).posSemidef
  have h : TendstoInDistribution C atTop id (fun _ => μ) G := by
    apply MeasureTheory.TendstoInDistribution.of_inner (P' := G) measurable_id.aemeasurable
    · intro n
      apply (MeasurableEquiv.toLp 2 (K → ℝ)).measurable.comp_aemeasurable
      apply aemeasurable_pi_iff.2
      intro j
      exact (Finset.aemeasurable_fun_sum _ (fun i _ =>
        (measurable_of_finite (fun z => moment features θ z j)).comp_aemeasurable
          (hLaw i).aemeasurable)).const_mul _
    · intro t
      let u : K → ℝ := WithLp.ofLp t
      let f (z : X × Bool) : ℝ := u ⬝ᵥ moment features θ z
      let F : EuclideanSpace ℝ K →L[ℝ] ℝ := innerSL ℝ t
      let V (i : ℕ) (ω : Ω) := f (W i ω)
      have hf := measurable_of_finite f
      have hm0 : ∫ ω, V 0 ω ∂μ = 0 :=
        ((hLaw 0).integral_comp hf.aestronglyMeasurable).trans
          (projectedMoment_mean features mass (fun x => (hm x).le) hMass θ u)
      have hv : Var[V 0; μ] = u ⬝ᵥ (I *ᵥ u) := by
        have hl := (hLaw 0).covariance_fun_comp hf.aemeasurable hf.aemeasurable
        have hV : AEMeasurable (V 0) μ := hf.comp_aemeasurable (hLaw 0).aemeasurable
        change cov[V 0,V 0; μ] = cov[f,f; P] at hl
        rw [covariance_self hV,
          covariance_self hf.aemeasurable] at hl
        exact hl.trans (projectedMoment_variance features mass (fun x => (hm x).le) hMass θ u)
      have hFmean : ∫ z, F z ∂G = 0 := by
        change (∫ z, F (id z) ∂G) = 0
        rw [F.integral_comp_comm (μ := G) IsGaussian.integrable_id]
        simp [G,gaussianLaw]
      have hFvar : Var[F; G] = u ⬝ᵥ (I *ᵥ u) := by
        change Var[fun z : EuclideanSpace ℝ K => ⟪t,z⟫;
          multivariateGaussian (0 : EuclideanSpace ℝ K) I] = _
        rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hI]
      have hF : HasLaw F (gaussianReal 0 (Var[V 0; μ]).toNNReal) G := by
        refine ⟨F.continuous.measurable.aemeasurable, ?_⟩
        rw [IsGaussian.map_eq_gaussianReal F, hFmean, hFvar, hv]
      have hScalar := tendstoInDistribution_inv_sqrt_mul_sum_sub hF
        ((hLaw 0).memLp_fun_comp (memLp_record P f 2))
        (hi.comp (fun _ => f) (fun _ => hf))
        (fun i => ((hLaw i).identDistrib (hLaw 0)).comp hf)
      have hEq (n : ℕ) (ω : Ω) :
          ⟪C n ω,t⟫ = (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V i ω := by
        simp only [C,PiLp.inner_apply,normalizedMoment,RCLike.inner_apply,
          conj_trivial, f,V,dotProduct]
        have he (j : K) : u j * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
            moment features θ (W i ω) j) =
          ∑ i ∈ Finset.range n, (Real.sqrt n)⁻¹ * (u j * moment features θ (W i ω) j) := by
          rw [← mul_assoc,Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        change (∑ j, u j * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          moment features θ (W i ω) j)) = _
        rw [show (∑ j, u j * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
            moment features θ (W i ω) j)) = ∑ j, ∑ i ∈ Finset.range n,
            (Real.sqrt n)⁻¹ * (u j * moment features θ (W i ω) j) from
          Finset.sum_congr rfl fun j _ => he j]
        rw [Finset.sum_comm (s := (Finset.univ : Finset K)) (t := Finset.range n)]
        simp only [Finset.mul_sum]
      have hFEq : (fun z ↦ ⟪id z,t⟫) = F := by ext z; simp [F,innerSL_apply_apply,real_inner_comm]
      rw [hFEq]
      convert hScalar using 1
      funext n ω
      rw [hEq,hm0,mul_zero,sub_zero]
  have ht := h.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : K => ℝ))
  simpa only [Function.comp_def,C,WithLp.ofLp_toLp,id_eq] using ht

end Sampling

section Fitted

variable [DecidableEq K] [MeasurableSpace X] [MeasurableSingletonClass X]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Econometrics.Inference.BinaryLogit (finiteLogitLaw empirical measurable_empirical empirical_tendsto_ae
  cellIndicator cellIndicator_integral iid_fit_consistent)

noncomputable def frequencies (W : ℕ → Ω → X × Bool) (n : ℕ) (ω : Ω) (z : X × Bool) : ℝ :=
  empirical W (cellIndicator z) n ω

theorem frequencies_measurable {W : ℕ → Ω → X × Bool} (hW : ∀ i, Measurable (W i)) (n : ℕ) :
    Measurable (frequencies W n) :=
  measurable_pi_iff.mpr fun z => measurable_empirical hW (cellIndicator z) n

omit [DecidableEq K] [IsProbabilityMeasure μ] in
theorem frequencies_tendsto_ae (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x) (hMass : (∑ x, mass x) = 1)
    (features : X → K → ℝ) (θ : K → ℝ) {W : ℕ → Ω → X × Bool} (hi : iIndepFun W μ)
    (hLaw : ∀ i, HasLaw (W i) (finiteLogitLaw mass hm hMass (index features) θ) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => frequencies W n ω) atTop (𝓝 (modelCell mass (index features) θ)) := by
  have hCells : ∀ᵐ ω ∂μ, ∀ z, Tendsto (fun n => frequencies W n ω z) atTop
      (𝓝 (modelCell mass (index features) θ z)) := by
    rw [ae_all_iff]
    intro z
    simpa only [frequencies,cellIndicator_integral] using empirical_tendsto_ae hi hLaw (cellIndicator z)
  exact hCells.mono fun ω hω => tendsto_pi_nhds.mpr hω

omit [DecidableEq K] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω] in
theorem criterion_frequencies (W : ℕ → Ω → X × Bool) (features : X → K → ℝ)
    (n : ℕ) (ω : Ω) (θ : K → ℝ) :
    cellCriterion (index features) (frequencies W n ω) θ =
      empirical W (cellLog (index features) θ) n ω := by
  classical
  unfold frequencies cellCriterion empirical
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [cellIndicator,ite_mul]

omit [DecidableEq K] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω] in
theorem normalizedMoment_eq (W : ℕ → Ω → X × Bool) (features : X → K → ℝ)
    (n : ℕ) (ω : Ω) (θ : K → ℝ) :
    (Real.sqrt n) • sampleMoment features (frequencies W n ω) θ =
      normalizedMoment W features θ n ω := by
  classical
  have he (j : K) : sampleMoment features (frequencies W n ω) θ j =
      (∑ i ∈ Finset.range n, moment features θ (W i ω) j) / n := by
    unfold frequencies sampleMoment empirical
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [cellIndicator,ite_mul]
  ext j
  rw [Pi.smul_apply,smul_eq_mul,he,normalizedMoment]
  by_cases hz : n = 0
  · simp [hz]
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).ne'
    field_simp
    rw [Real.sq_sqrt hn,mul_comm]

omit [Fintype X] [DecidableEq K] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem continuous_index (features : X → K → ℝ) (x : X) : Continuous (fun θ => index features θ x) :=
  continuous_const.dotProduct continuous_id

/-- On a nonempty compact parameter set, finite observations permit a
measurable choice of an exact likelihood maximizer for every sample size. -/
theorem exists_measurable_fit {C : Set (K → ℝ)} (hCompact : IsCompact C) (hne : C.Nonempty)
    (features : X → K → ℝ) (W : ℕ → Ω → X × Bool) (hW : ∀ i, Measurable (W i)) :
    ∃ fit : ℕ → Ω → C, (∀ n, Measurable (fit n)) ∧
      ∀ n ω, IsMaxOn (cellCriterion (index features) (frequencies W n ω)) C (fit n ω) := by
  classical
  let Q (n : ℕ) (z : Fin n → X × Bool) (θ : K → ℝ) :=
    (∑ i, cellLog (index features) θ (z i)) / n
  have hQ (n : ℕ) (z : Fin n → X × Bool) : Continuous (Q n z) :=
    (continuous_finsetSum _ fun i _ =>
      continuous_cellLog (index features) (continuous_index features) (z i)).div_const _
  have hSelect (n : ℕ) (z : Fin n → X × Bool) : ∃ a : C, IsMaxOn (Q n z) C a := by
    obtain ⟨θ,hθ,hM⟩ := hCompact.exists_isMaxOn hne (hQ n z).continuousOn
    exact ⟨⟨θ,hθ⟩,hM⟩
  choose select hMax using hSelect
  let sample (n : ℕ) (ω : Ω) (i : Fin n) := W i ω
  refine ⟨fun n ω => select n (sample n ω),fun n => (measurable_of_finite (select n)).comp
    (measurable_pi_iff.mpr fun i => hW i), fun n ω => ?_⟩
  have he : cellCriterion (index features) (frequencies W n ω) = Q n (sample n ω) := by
    funext θ
    rw [criterion_frequencies]
    simp only [Q,sample,empirical]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => cellLog (index features) θ (W i ω))]
  rw [he]
  exact hMax n (sample n ω)

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem continuous_designMass (x : X) : Continuous (fun p : X × Bool → ℝ => designMass p x) :=
  continuous_finsetSum _ fun b _ => continuous_apply (x,b)

private theorem continuous_information (features : X → K → ℝ) :
    Continuous (fun z : (X × Bool → ℝ) × (K → ℝ) => information features (designMass z.1) z.2) := by
  apply continuous_matrix
  intro j k
  refine continuous_finsetSum _ fun x _ => ?_
  have h := continuous_logistic.comp ((continuous_index features x).comp
    (continuous_snd : Continuous (fun z : (X × Bool → ℝ) × (K → ℝ) => z.2)))
  exact ((((continuous_designMass x).comp
    (continuous_fst : Continuous (fun z : (X × Bool → ℝ) × (K → ℝ) => z.1))).mul
    (h.mul (continuous_const.sub h))).mul_const _).mul_const _

private theorem continuousAt_secant (features : X → K → ℝ) (p : X × Bool → ℝ) (θ : K → ℝ) :
    ContinuousAt (fun z : (X × Bool → ℝ) × (K → ℝ) =>
      secant features (designMass z.1) θ z.2) (p,θ) := by
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro k
  apply tendsto_finsetSum _
  intro x _
  have hDiff := (hasDerivAt_logistic (index features θ x)).differentiableAt
  let a (z : (X × Bool → ℝ) × (K → ℝ)) := index features z.2 x
  have ha : ContinuousAt a (p,θ) := ((continuous_index features x).comp continuous_snd).continuousAt
  have hb : ContinuousAt (dslope logistic (index features θ x)) (a (p,θ)) :=
    continuousAt_dslope_same.mpr hDiff
  have h := hb.comp ha
  have hw : ContinuousAt (fun z : (X × Bool → ℝ) × (K → ℝ) => designMass z.1 x) (p,θ) :=
    ((continuous_designMass x).comp continuous_fst).continuousAt
  exact (((hw.mul h).mul_const _).mul_const _)

omit [DecidableEq K] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem secant_self (features : X → K → ℝ) (mass : X → ℝ) (θ : K → ℝ) :
    secant features mass θ θ = information features mass θ := by
  ext j k
  simp only [secant,information,Matrix.of_apply,dslope_same,(hasDerivAt_logistic _).deriv]

private theorem measurable_dslope_logistic (a : ℝ) : Measurable (dslope logistic a) := by
  classical
  rw [show dslope logistic a = fun x => if x ∈ ({a} : Set ℝ) then deriv logistic a else slope logistic a x
    from by funext x; simp only [dslope,Function.update_apply,Set.mem_singleton_iff]]
  apply Measurable.ite (measurableSet_singleton _) measurable_const
  rw [show slope logistic a = fun x => (logistic x-logistic a)/(x-a)
    from funext fun x => slope_def_field _ _ _]
  exact (continuous_logistic.measurable.sub_const _).div (measurable_id.sub_const _)

private theorem measurable_secant (features : X → K → ℝ) (θ : K → ℝ) :
    Measurable (fun z : (X × Bool → ℝ) × (K → ℝ) => secant features (designMass z.1) θ z.2) := by
  apply (Matrix.ofMeasurableEquiv K K ℝ).measurable.comp
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun k => ?_
  refine Finset.measurable_sum _ fun x _ => ?_
  have ha := ((continuous_designMass x).comp
    (continuous_fst : Continuous (fun z : (X × Bool → ℝ) × (K → ℝ) => z.1))).measurable
  have hb := (measurable_dslope_logistic (index features θ x)).comp
    ((continuous_index features x).comp
      (continuous_snd : Continuous (fun z : (X × Bool → ℝ) × (K → ℝ) => z.2))).measurable
  exact ((ha.mul hb).mul_const _).mul_const _

private theorem loading_info {I : Matrix K K ℝ} (h : I.PosDef) :
    loading I (1 : Matrix K K ℝ) = I⁻¹ := by
  have hu : IsUnit I.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have hI : Function.Injective I.mulVec := Matrix.mulVec_injective_of_det_ne_zero h.det_pos.ne'
  have hN := normal_det_ne_zero I 1 hI Matrix.PosDef.one
  calc
    loading I 1 = loading I 1 * (I * I⁻¹) := by rw [Matrix.mul_nonsing_inv I hu, Matrix.mul_one]
    _ = I⁻¹ := by rw [← Matrix.mul_assoc, loading_mul I 1 hN, Matrix.one_mul]

private theorem sandwich_info {I : Matrix K K ℝ} (h : I.PosDef) :
    sandwich (loading I (1 : Matrix K K ℝ)) I = I⁻¹ := by
  have hT : Iᵀ = I := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  rw [sandwich, loading_info h, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mul, Matrix.transpose_nonsing_inv, hT]

noncomputable def fittedInformation (W : ℕ → Ω → X × Bool) (features : X → K → ℝ)
    (fit : ℕ → Ω → K → ℝ) (n : ℕ) (ω : Ω) : Matrix K K ℝ :=
  information features (designMass (frequencies W n ω)) (fit n ω)

set_option maxHeartbeats 300000 in
/-- Compact finite-support logit maximizers have a joint Gaussian root-n
coefficient limit with inverse Fisher information as the covariance. The actual
plug-in sample information converges to the same population information. -/
theorem iid_fit_limit (mass : X → ℝ) (hm : ∀ x, 0 < mass x) (hMass : (∑ x, mass x) = 1)
    (features : X → K → ℝ) (hSpan : Function.Injective (index features)) {θ : K → ℝ}
    {C : Set (K → ℝ)} (hCompact : IsCompact C) (hInterior : θ ∈ interior C)
    (W : ℕ → Ω → X × Bool) (hW : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hLaw : ∀ i, HasLaw (W i) (finiteLogitLaw mass (fun x => (hm x).le) hMass (index features) θ) μ)
    (fit : ℕ → Ω → C) (hFit : ∀ n, Measurable (fit n))
    (hMax : ∀ n ω, IsMaxOn (cellCriterion (index features) (frequencies W n ω)) C (fit n ω)) :
    let I := information features mass θ
    let G := gaussianLaw I
    let limit := fun z : EuclideanSpace ℝ K => -(I⁻¹ *ᵥ WithLp.ofLp z)
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • ((fit n ω : K → ℝ)-θ))
      atTop limit (fun _ => μ) G ∧
    HasGaussianLaw limit G ∧
    scoreCovariance G limit = I⁻¹ ∧
    TendstoInMeasure μ (fittedInformation W features (fun n ω => fit n ω)) atTop (fun _ => I) := by
  dsimp only
  let p := modelCell mass (index features) θ
  let I := information features mass θ
  let G : Measure (EuclideanSpace ℝ K) := gaussianLaw I
  let _ : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  let S : EuclideanSpace ℝ K → K → ℝ := WithLp.ofLp
  let est : ℕ → Ω → K → ℝ := fun n ω => fit n ω
  let θC : C := ⟨θ,interior_subset hInterior⟩
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hCompact
  have hPos := information_posDef features mass hm hSpan θ
  have hEstm (n : ℕ) : Measurable (est n) := measurable_subtypeVal.comp (hFit n)
  have hConsSub : TendstoInMeasure μ fit atTop (fun _ => θC) := by
    let ind (a : C) := index features a
    have hc (x : X) : Continuous (fun a : C => ind a x) :=
      (continuous_index features x).comp continuous_subtypeVal
    have hi' : Function.Injective ind := hSpan.comp Subtype.val_injective
    exact iid_fit_consistent mass hm hMass ind hc hi' θC W hW hi hLaw fit
      (fun n => ae_of_all _ fun ω => by
        have h := hMax n ω θC.property
        change cellCriterion (index features) (frequencies W n ω) θ ≤
          cellCriterion (index features) (frequencies W n ω) (fit n ω) at h
        rw [criterion_frequencies,criterion_frequencies] at h
        exact h)
  have hCons : TendstoInMeasure μ est atTop (fun _ => θ) :=
    tendstoInMeasure_continuousAt_const hConsSub continuous_subtypeVal.continuousAt
  have hp : TendstoInMeasure μ (frequencies W) atTop (fun _ => p) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (frequencies_measurable hW n).aestronglyMeasurable)
      (frequencies_tendsto_ae mass (fun x => (hm x).le) hMass features θ hi hLaw)
  let param (n : ℕ) (ω : Ω) : (X × Bool → ℝ) × (K → ℝ) := (frequencies W n ω,est n ω)
  have hpθ : TendstoInMeasure μ param atTop (fun _ => (p,θ)) := tendstoInMeasure_prod_const hp hCons
  have hpm (n : ℕ) : Measurable (param n) := (frequencies_measurable hW n).prodMk (hEstm n)
  let J (n : ℕ) (ω : Ω) := secant features (designMass (frequencies W n ω)) θ (est n ω)
  let sec (z : (X × Bool → ℝ) × (K → ℝ)) : Matrix K K ℝ :=
    secant features (designMass z.1) θ z.2
  let info (z : (X × Bool → ℝ) × (K → ℝ)) : Matrix K K ℝ :=
    information features (designMass z.1) z.2
  have hsec : ContinuousAt sec (p,θ) := continuousAt_secant features p θ
  have hsecAt : sec (p,θ) = I := by
    dsimp only [sec,p,I]
    rw [designMass_modelCell,secant_self]
  have hinfo : Continuous info := continuous_information features
  have hinfoAt : info (p,θ) = I := by
    dsimp only [info,p,I]
    rw [designMass_modelCell]
  have hJ : TendstoInMeasure μ J atTop (fun _ => I) := by
    have h := tendstoInMeasure_continuousAt_const (f := sec) hpθ hsec
    change TendstoInMeasure μ J atTop (fun _ => sec (p,θ)) at h
    rwa [hsecAt] at h
  have hsecm : Measurable sec := measurable_secant features θ
  have hJM (n : ℕ) : Measurable (J n) := by
    change Measurable (sec ∘ param n)
    exact hsecm.comp (hpm n)
  have hInfo : TendstoInMeasure μ (fittedInformation W features est) atTop (fun _ => I) := by
    have h := tendstoInMeasure_continuousAt_const (f := info) hpθ hinfo.continuousAt
    change TendstoInMeasure μ (fittedInformation W features est) atTop (fun _ => info (p,θ)) at h
    rwa [hinfoAt] at h
  have hBad := probability_not_interior_tendsto_zero hInterior hCons
  let m (n : ℕ) (ω : Ω) := sampleMoment features (frequencies W n ω)
  have hFOC : TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n •
      (((J n ω)ᵀ * (1 : Matrix K K ℝ)) *ᵥ m n ω (est n ω))) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBad (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hω hgood
    have hz := sampleMoment_eq_zero_of_interior_max features (frequencies W n ω) hgood (hMax n ω)
    simp [m,hz,hε.not_ge] at hω
  have hN := normal_det_ne_zero I (1 : Matrix K K ℝ)
    (Matrix.mulVec_injective_of_det_ne_zero hPos.det_pos.ne') Matrix.PosDef.one
  have hParams : TendstoInMeasure μ (fun n ω => (J n ω,J n ω,(1 : Matrix K K ℝ))) atTop
      (fun _ => (I,I,1)) :=
    tendstoInMeasure_continuousAt_const hJ
      (f := fun A => (A,A,(1 : Matrix K K ℝ))) (by fun_prop)
  have hScore : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • m n ω θ) atTop S (fun _ => μ) G := by
    simp only [m,normalizedMoment_eq]
    exact normalizedMoment_clt mass hm hMass features hSpan θ W hi hLaw
  have hBoth : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n • m n ω θ,Real.sqrt n • (est n ω-θ)))
      atTop (fun z => (S z,-(loading I (1 : Matrix K K ℝ) *ᵥ S z))) (fun _ => μ) G :=
    tendstoInDistribution_gmm (μ := μ) (ν := G) (I := K) (K := K)
      est θ (fun n : ℕ => Real.sqrt n) m J J (fun _ _ => 1) I 1 S hN hParams
      (fun n => ((hJM n).prodMk ((hJM n).prodMk measurable_const)).aemeasurable)
      (fun n => (hEstm n).aemeasurable)
      (fun n ω => sampleMoment_sub features (frequencies W n ω) θ (est n ω)) hScore hFOC
  have hCoeff := hBoth.continuous_comp (g := Prod.snd) continuous_snd
  obtain ⟨hG,hCov⟩ := gaussian_error_covariance (μ := G) I (1 : Matrix K K ℝ) S (gaussianLaw_hasGaussian I)
  have hLoad : loading I (1 : Matrix K K ℝ) = I⁻¹ := loading_info hPos
  rw [gaussianLaw_covariance hPos.posSemidef, sandwich_info hPos] at hCov
  change TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω-θ))
    atTop (fun z => -(loading I (1 : Matrix K K ℝ) *ᵥ S z)) (fun _ => μ) G at hCoeff
  rw [hLoad] at hCoeff hG hCov
  refine ⟨?_,?_,?_,hInfo⟩
  · exact hCoeff
  · exact hG
  · exact hCov

set_option maxHeartbeats 300000 in
/-- A nonzero coefficient contrast has feasible normal coverage using the
inverse of the fitted information. -/
theorem iid_fit_contrast_coverage (mass : X → ℝ) (hm : ∀ x, 0 < mass x) (hMass : (∑ x, mass x) = 1)
    (features : X → K → ℝ) (hSpan : Function.Injective (index features)) {θ : K → ℝ}
    {C : Set (K → ℝ)} (hCompact : IsCompact C) (hInterior : θ ∈ interior C)
    (W : ℕ → Ω → X × Bool) (hW : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hLaw : ∀ i, HasLaw (W i) (finiteLogitLaw mass (fun x => (hm x).le) hMass (index features) θ) μ)
    (fit : ℕ → Ω → C) (hFit : ∀ n, Measurable (fit n))
    (hMax : ∀ n ω, IsMaxOn (cellCriterion (index features) (frequencies W n ω)) C (fit n ω))
    {c : K → ℝ} (hc : c ≠ 0) {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    Tendsto (fun (n : ℕ) => μ.real {ω | c ⬝ᵥ θ ∈ contrastConfidenceSet (fit n ω) c
      (fittedInformation W features (fun j u => fit j u) n ω)⁻¹ (Real.sqrt n) cutoff}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-cutoff) cutoff))) := by
  let I := information features mass θ
  let G : Measure (EuclideanSpace ℝ K) := gaussianLaw I
  let _ : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  let limit (z : EuclideanSpace ℝ K) := -(I⁻¹ *ᵥ WithLp.ofLp z)
  let est : ℕ → Ω → K → ℝ := fun n ω => fit n ω
  obtain ⟨hLim,hGauss,hCov,hInfo⟩ :=
    iid_fit_limit (μ := μ) mass hm hMass features hSpan hCompact hInterior W hW hi hLaw fit hFit hMax
  change scoreCovariance G limit = I⁻¹ at hCov
  have hPos := information_posDef features mass hm hSpan θ
  have hInv : ContinuousAt (fun A : Matrix K K ℝ => A⁻¹) I := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hPos.det_pos.ne'
  have hPlug : TendstoInMeasure μ (fun n ω => (fittedInformation W features est n ω)⁻¹)
      atTop (fun _ => scoreCovariance G limit) := by
    rw [hCov]
    exact tendstoInMeasure_continuousAt_const hInfo hInv
  have hMInv : Measurable (fun A : Matrix K K ℝ => A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  let info (z : (X × Bool → ℝ) × (K → ℝ)) : Matrix K K ℝ :=
    information features (designMass z.1) z.2
  have hInfoM : Measurable info := (continuous_information features).measurable
  have hMap : Measurable (fun z => (info z)⁻¹) := hMInv.comp hInfoM
  have hArgM (n : ℕ) : Measurable (fun ω => (frequencies W n ω,est n ω)) :=
    (frequencies_measurable hW n).prodMk (measurable_subtypeVal.comp (hFit n))
  have hFitM (n : ℕ) : Measurable (fun ω => (fittedInformation W features est n ω)⁻¹) :=
    by
      change Measurable ((fun z => (info z)⁻¹) ∘ (fun ω => (frequencies W n ω,est n ω)))
      exact hMap.comp (hArgM n)
  have hVar : 0 < contrastVariance c (scoreCovariance G limit) := by
    rw [hCov, contrastVariance]
    simpa only [show star c = c from rfl] using hPos.inv.dotProduct_mulVec_pos hc
  let L : (K → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => c ⬝ᵥ (-(I⁻¹ *ᵥ x))
      map_add' := by
        intro a b
        change c ⬝ᵥ (-(I⁻¹ *ᵥ (a+b))) = c ⬝ᵥ (-(I⁻¹ *ᵥ a)) + c ⬝ᵥ (-(I⁻¹ *ᵥ b))
        have hn : -(I⁻¹ *ᵥ a + I⁻¹ *ᵥ b) = -(I⁻¹ *ᵥ a) + -(I⁻¹ *ᵥ b) := by
          funext j
          simp only [Pi.neg_apply,Pi.add_apply]
          ring
        rw [Matrix.mulVec_add,hn,dotProduct_add]
      map_smul' := by
        intro a b
        change c ⬝ᵥ (-(I⁻¹ *ᵥ (a • b))) = a • (c ⬝ᵥ (-(I⁻¹ *ᵥ b)))
        rw [Matrix.mulVec_smul,← smul_neg,dotProduct_smul] }
  let F := L.toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K => ℝ)).toContinuousLinearMap
  have hCenter : ∫ z, c ⬝ᵥ limit z ∂G = 0 := by
    change (∫ z, F (id z) ∂G) = _
    rw [F.integral_comp_comm (μ := G) IsGaussian.integrable_id]
    simp [G,gaussianLaw]
  exact feasible_contrast_coverage (μ := μ) (ν := G) est θ c (fun n : ℕ => Real.sqrt n)
    (fun n ω => (fittedInformation W features est n ω)⁻¹) limit
    hLim hGauss hCenter hVar hPlug (fun n => (hFitM n).aemeasurable) cutoff hcutoff

end Fitted

end Econometrics.Inference.FiniteLogit
