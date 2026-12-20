module

public import Econometrics.Estimation.Extremum
public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Econometrics.Statistics.Sampling.StochasticOrder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Approximate estimators and inversion of estimating equations

Uniform score convergence and separation give Z consistency by applying extremum
consistency to the score norm. For the linear representation a different argument
suffices: population differentiability at the root, consistency, tight scores,
a negligible local empirical increment and a negligible scaled fitting residual.
The scaled error need not be assumed tight. See van der Vaart (1998), §§5.2–5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Econometrics.Statistics
open scoped Topology

namespace Econometrics.Estimation

variable {Ω Θ E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

/-- Consistency on a possibly changing search domain. Uniform control of the
score off the fitted points is unnecessary. The fit and the two norm bounds
may fail on events with vanishing probability. -/
theorem tendstoInMeasure_of_local_root [PseudoMetricSpace Θ]
    {θ : Θ} {ψ : Θ → E} {ψn : ℕ → Ω → Θ → E} {fit : ℕ → Ω → Θ}
    {U R : ℕ → Ω → ℝ} (domain : ℕ → Set Θ) (bad : ℕ → Set Ω)
    (hzero : ψ θ = 0)
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ t ∈ domain n, ε ≤ dist t θ → δ ≤ ‖ψ t‖)
    (hfit : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ω ∉ bad n → fit n ω ∈ domain n ∧
      ‖ψn n ω (fit n ω) - ψ (fit n ω)‖ ≤ U n ω ∧ ‖ψn n ω (fit n ω)‖ ≤ R n ω)
    (hbad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0))
    (hu : TendstoInMeasure μ U atTop (fun _ => 0))
    (hr : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ fit atTop (fun _ => θ) := by
  refine tendstoInMeasure_of_local_gap (fun t => ‖ψ t - ψ θ‖) domain bad
    (by simpa [hzero] using hsep) ?_ hbad hu hr
  filter_upwards [hfit] with n hn
  filter_upwards [hn] with ω h hw
  obtain ⟨hm,he,hf⟩ := h hw
  refine ⟨hm, ?_⟩
  rw [hzero, sub_zero]
  have ha := norm_sub_le (ψn n ω (fit n ω)) (ψn n ω (fit n ω) - ψ (fit n ω))
  rw [sub_sub_cancel] at ha
  linarith [norm_nonneg (ψn n ω (fit n ω) - ψ (fit n ω))]

/-- Consistency of approximate Z-roots. A uniform bound on the difference of
score vectors controls the entire criterion given by the score norm. -/
theorem tendstoInMeasure_of_approximate_root
    [PseudoMetricSpace Θ]
    {θ : Θ} {ψ : Θ → E} {ψn : ℕ → Ω → Θ → E} {fit : ℕ → Ω → Θ}
    {U R : ℕ → Ω → ℝ} (hzero : ψ θ = 0)
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ t, ε ≤ dist t θ → δ ≤ ‖ψ t‖)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ∀ t, ‖ψn n ω t - ψ t‖ ≤ U n ω)
    (hf : ∀ n, ∀ᵐ ω ∂μ, ‖ψn n ω (fit n ω)‖ ≤ R n ω)
    (hu0 : TendstoInMeasure μ U atTop (fun _ => 0))
    (hr0 : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ fit atTop (fun _ => θ) := by
  apply tendstoInMeasure_of_approximate_minimizer (Q := fun t => ‖ψ t‖)
    (Qn := fun n ω t => ‖ψn n ω t‖) _ _ _ hu0 hr0
  · simpa [SeparatedMinimum, hzero] using hsep
  · intro n
    filter_upwards [hb n] with ω h t
    exact (abs_norm_sub_norm_le _ _).trans (h t)
  · intro n
    filter_upwards [hf n] with ω h
    exact h.trans (le_add_of_nonneg_left (norm_nonneg _))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Near a point with identity derivative, the inverse linearization error is
arbitrarily small relative to the transformed error, including zero errors. -/
private theorem inverse_bound {g : P → P} {θ : P}
    (hg : HasFDerivAt g (ContinuousLinearMap.id ℝ P) θ) (hg0 : g θ = 0)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 θ, ‖(x - θ) - g x‖ ≤ c * ‖g x‖ := by
  filter_upwards [hg.isLittleO.def (lt_min (by norm_num : (0:ℝ) < 1/2) (half_pos hc))] with x hx
  change ‖g x - g θ - (x - θ)‖ ≤ min (1/2 : ℝ) (c/2) * ‖x - θ‖ at hx
  rw [hg0, sub_zero, norm_sub_rev] at hx
  have h₁ := hx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have h₂ := hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have h₃ : ‖x - θ‖ ≤ 2 * ‖g x‖ := by
    have h := norm_add_le (x - θ - g x) (g x)
    rw [sub_add_cancel] at h
    linarith
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ (half_pos hc).le).trans_eq (by ring))

variable [IsProbabilityMeasure μ]

/-- Invert a deterministic transform at a consistent random input. The perturbation
can depend on the leading term and the fit. -/
theorem tendstoInMeasure_inverse_remainder
    {g : P → P} {θ : P} {fit lead : ℕ → Ω → P} {scale : ℕ → ℝ}
    (hg : HasFDerivAt g (ContinuousLinearMap.id ℝ P) θ) (hg0 : g θ = 0)
    (hfit : TendstoInMeasure μ fit atTop (fun _ => θ))
    (hb : BoundedInProbability μ lead)
    (hp : TendstoInMeasure μ (fun n ω => scale n • g (fit n ω) - lead n ω)
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => scale n • (fit n ω - θ) - lead n ω)
      atTop (fun _ => 0) := by
  have hpair : TendstoInMeasure μ (fun n ω => (fit n ω, scale n • g (fit n ω) - lead n ω))
      atTop (fun _ => (θ, (0 : P))) := tendstoInMeasure_prod_const (E := P) (F := P) hfit hp
  refine BoundedInProbability.tendstoInMeasure_of_local_bound
    (E := P) (F := P × P) (G := P)
    (R := fun n ω => scale n • (fit n ω - θ) - lead n ω) hb hpair ?_
  intro K hK ε hε
  let c := (ε / 2) / (K + 1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ, hd, hs⟩ := Metric.eventually_nhds_iff.mp (inverse_bound hg hg0 hc)
  refine ⟨min δ (min 1 (ε/2)), by positivity, ?_⟩
  intro n ω hn hh
  let x := fit n ω
  let a := lead n ω
  let b := scale n • g x
  change max (dist x θ) (dist (b - a) 0) < _ at hh
  rw [dist_zero_right] at hh
  have hx : dist x θ < δ := lt_of_le_of_lt (le_max_left _ _) (lt_min_iff.mp hh).1
  have hb' := lt_of_le_of_lt (le_max_right _ _) (lt_min_iff.mp hh).2
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hb'
  have hk : ‖b‖ ≤ K + 1 := by
    have h := norm_add_le (b-a) a
    rw [sub_add_cancel] at h
    change ‖a‖ < K at hn
    linarith
  have he : ‖scale n • (x - θ) - b‖ ≤ ε / 2 := by
    calc
      _ = ‖scale n‖ * ‖x - θ - g x‖ := by unfold b; rw [← smul_sub, norm_smul]
      _ ≤ ‖scale n‖ * (c * ‖g x‖) := mul_le_mul_of_nonneg_left (hs hx) (norm_nonneg _)
      _ = c * ‖b‖ := by unfold b; rw [norm_smul, mul_left_comm]
      _ ≤ c * (K + 1) := mul_le_mul_of_nonneg_left hk hc.le
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity : K + 1 ≠ 0)
  have ht := norm_add_le (scale n • (x - θ) - b) (b - a)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans_lt (by linarith)

variable [NormedSpace ℝ E] {θ : P} {fit : ℕ → Ω → P} {scale : ℕ → ℝ}
  {ψ : P → E} {ψn : ℕ → Ω → P → E}

/-- Asymptotic linearity at a nonsingular population root. The local increment
is the empirical score change minus its population counterpart at the fit.
A uniform law on an entire neighborhood is unnecessary for this step. -/
theorem approximate_root_linearization (J : P ≃L[ℝ] E)
    (hg : HasFDerivAt ψ J.toContinuousLinearMap θ) (hzero : ψ θ = 0)
    (hfit : TendstoInMeasure μ fit atTop (fun _ => θ))
    (hb : BoundedInProbability μ (fun n ω => -(J.symm (scale n • ψn n ω θ))))
    (hf : TendstoInMeasure μ (fun n ω => scale n • ψn n ω (fit n ω)) atTop (fun _ => 0))
    (hl : TendstoInMeasure μ (fun n ω =>
      scale n • (ψn n ω (fit n ω) - ψn n ω θ - (ψ (fit n ω) - ψ θ))) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω =>
      scale n • (fit n ω - θ) - (-(J.symm (scale n • ψn n ω θ)))) atTop (fun _ => 0) := by
  have hd : HasFDerivAt (J.symm ∘ ψ) (ContinuousLinearMap.id ℝ P) θ := by
    have h := J.symm.toContinuousLinearMap.hasFDerivAt.comp θ hg
    have he : J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ P := by ext x; simp
    rw [he] at h
    exact h
  refine tendstoInMeasure_inverse_remainder hd (by simp [hzero]) hfit hb ?_
  let f : E × E → P := fun z => J.symm (z.1 - z.2)
  have hm := tendstoInMeasure_continuousAt_const (f := f)
    (tendstoInMeasure_prod_const hf hl) (by unfold f; fun_prop)
  have he (u v w : E) : u - (u - v - w) = w + v := by abel
  simpa only [f, hzero, sub_zero, smul_sub, he, map_add, map_smul,
    sub_neg_eq_add, Function.comp_apply, map_zero] using hm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology P] {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {S : Ω' → E}

/-- A Gaussian score limit, transported by the negative inverse derivative,
is the scaled estimator limit. The convergence works for non-Gaussian scores too. -/
theorem approximate_root_limit (J : P ≃L[ℝ] E)
    (hg : HasFDerivAt ψ J.toContinuousLinearMap θ) (hzero : ψ θ = 0)
    (hfit : TendstoInMeasure μ fit atTop (fun _ => θ))
    (hs : TendstoInDistribution (fun n ω => scale n • ψn n ω θ)
      atTop S (fun _ => μ) ν)
    (hf : TendstoInMeasure μ (fun n ω => scale n • ψn n ω (fit n ω)) atTop (fun _ => 0))
    (hl : TendstoInMeasure μ (fun n ω =>
      scale n • (ψn n ω (fit n ω) - ψn n ω θ - (ψ (fit n ω) - ψ θ))) atTop (fun _ => 0))
    (hm : ∀ n, AEMeasurable (fit n) μ) :
    TendstoInDistribution (fun n ω => scale n • (fit n ω - θ))
      atTop (fun ω => -(J.symm (S ω))) (fun _ => μ) ν := by
  have h := hs.continuous_comp (g := fun x => -(J.symm x)) (by fun_prop)
  have hb := boundedAlong_of_tendstoInDistribution h
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h
    (approximate_root_linearization J hg hzero hfit hb hf hl) ?_
  intro n
  exact (show Continuous (fun x : P => scale n • (x - θ)) by fun_prop).measurable.comp_aemeasurable (hm n)

omit [SecondCountableTopology P] [IsProbabilityMeasure ν] in
/-- In particular the root limit is Gaussian if the score limit is. -/
theorem approximate_root_gaussian (J : P ≃L[ℝ] E) (hs : HasGaussianLaw S ν) :
    HasGaussianLaw (fun ω => -(J.symm (S ω))) ν :=
  hs.map_fun (-J.symm.toContinuousLinearMap)

/-- The covariance sandwich on Hilbert spaces. Each contrast is pulled back
through the adjoint of the negative inverse derivative. -/
theorem approximate_root_covariance {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (J : H ≃L[ℝ] K) {Z : Ω' → K} (hZ : HasGaussianLaw Z ν) (u v : H) :
    covarianceBilin (ν.map (fun ω => -(J.symm (Z ω)))) u v =
      covarianceBilin (ν.map Z) ((-J.symm.toContinuousLinearMap).adjoint u)
        ((-J.symm.toContinuousLinearMap).adjoint v) := by
  have h : MemLp id 2 (ν.map Z) := (memLp_map_measure_iff
    measurable_id.aestronglyMeasurable hZ.aemeasurable).2 hZ.memLp_two
  have hmap := AEMeasurable.map_map_of_aemeasurable
    (μ := ν) (g := (-J.symm.toContinuousLinearMap : K → H))
    (-J.symm.toContinuousLinearMap).continuous.measurable.aemeasurable hZ.aemeasurable
  have he := covarianceBilin_map h (-J.symm.toContinuousLinearMap) u v
  exact (congrArg (fun ρ : Measure H => covarianceBilin ρ u v) hmap.symm).trans he

end Econometrics.Estimation
