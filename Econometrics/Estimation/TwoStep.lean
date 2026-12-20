module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Two-step estimating equations

An invertible target Jacobian solves the local estimating equation. The nuisance
derivative acts on the first-step influence before applying the target inverse.
-/

@[expose] public section

open Filter MeasureTheory Econometrics.Statistics
open scoped Topology

namespace Econometrics.Estimation.TwoStep

variable {P N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The target influence given the target score and the first-step influence. -/
def influence (J : P ≃L[ℝ] P) (H : N →L[ℝ] P) (s : P) (l : N) : P :=
  -(J.symm (s + H l))

/-- Solving the scaled sample equation gives the target influence and the two residual
contributions. The same identity applies to any finite sample size. -/
theorem error_eq (J : P ≃L[ℝ] P) (H : N →L[ℝ] P)
    (δ : P) (η l r : N) (s e : P)
    (hFirst : η = l + r) (hSecond : J δ + (s + H η) = e) :
    δ = influence J H s l + J.symm (e - H r) := by
  apply J.injective
  rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  unfold influence
  rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rw [hFirst, map_add] at hSecond
  rw [← hSecond]
  abel

theorem influence_zero_derivative (J : P ≃L[ℝ] P) (s : P) (l : N) :
    influence J (0 : N →L[ℝ] P) s l = -(J.symm s) := by
  simp [influence]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- A joint limit of the two primitive scores transfers to a joint limit of those
same scores and the scaled target error. Both step residuals vanish in probability. -/
theorem tendstoInDistribution_joint
    (J : P ≃L[ℝ] P) (H : N →L[ℝ] P) (δ : ℕ → Ω → P)
    (η l r : ℕ → Ω → N) (s e : ℕ → Ω → P) (L : Ω' → P × N)
    (hFirst : ∀ n ω, η n ω = l n ω + r n ω)
    (hSecond : ∀ n ω, J (δ n ω) + (s n ω + H (η n ω)) = e n ω)
    (hScore : TendstoInDistribution (fun n ω => (s n ω, l n ω)) atTop L (fun _ => μ) ν)
    (hRem : TendstoInMeasure μ (fun n ω => (e n ω, r n ω)) atTop (fun _ => (0, 0)))
    (hMeas : ∀ n, AEMeasurable (fun ω => (e n ω, r n ω)) μ) :
    TendstoInDistribution (fun n ω => ((s n ω, l n ω), δ n ω)) atTop
      (fun ω => (L ω, influence J H (L ω).1 (L ω).2)) (fun _ => μ) ν := by
  let f (p : (P × N) × (P × N)) : (P × N) × P :=
    (p.1, influence J H p.1.1 p.1.2 + J.symm (p.2.1 - H p.2.2))
  have hf : Continuous f := by unfold f influence; fun_prop
  have h := hScore.continuous_comp_prodMk_of_tendstoInMeasure_const (g := f) hf hRem hMeas
  refine h.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
    (Filter.Eventually.of_forall fun ω => ?_)
  · exact congrArg (fun a => ((s n ω, l n ω), a))
      (error_eq J H (δ n ω) (η n ω) (l n ω) (r n ω) (s n ω) (e n ω)
        (hFirst n ω) (hSecond n ω)).symm
  · simp [f]

/-- The joint score theorem applied to an empirical moment. The first step has a
scaled influence representation and the empirical Taylor and fitting errors are
negligible on the same scale. -/
theorem tendstoInDistribution_estimatingEquation
    (J : P ≃L[ℝ] P) (H : N →L[ℝ] P) (target : ℕ → Ω → P) (θ : P)
    (nuisance : ℕ → Ω → N) (η : N) (scale : ℕ → ℝ)
    (moment : ℕ → Ω → P → N → P) (l r : ℕ → Ω → N) (rem : ℕ → Ω → P)
    (L : Ω' → P × N)
    (hFirst : ∀ n ω, scale n • (nuisance n ω - η) = l n ω + r n ω)
    (hTaylor : ∀ n ω, moment n ω (target n ω) (nuisance n ω) =
      J (target n ω - θ) + (moment n ω θ η + H (nuisance n ω - η)) + rem n ω)
    (hScore : TendstoInDistribution (fun n ω => (scale n • moment n ω θ η, l n ω))
      atTop L (fun _ => μ) ν)
    (hFitted : TendstoInMeasure μ
      (fun n ω => scale n • moment n ω (target n ω) (nuisance n ω)) atTop (fun _ => 0))
    (hTaylorRem : TendstoInMeasure μ (fun n ω => scale n • rem n ω) atTop (fun _ => 0))
    (hFirstRem : TendstoInMeasure μ r atTop (fun _ => 0))
    (hMeasFitted : ∀ n, AEMeasurable
      (fun ω => scale n • moment n ω (target n ω) (nuisance n ω)) μ)
    (hMeasTaylor : ∀ n, AEMeasurable (fun ω => scale n • rem n ω) μ)
    (hMeasFirst : ∀ n, AEMeasurable (r n) μ) :
    TendstoInDistribution (fun n ω =>
      ((scale n • moment n ω θ η, l n ω), scale n • (target n ω - θ))) atTop
      (fun ω => (L ω, influence J H (L ω).1 (L ω).2)) (fun _ => μ) ν := by
  let fitted (n : ℕ) (ω : Ω) := scale n • moment n ω (target n ω) (nuisance n ω)
  let taylor (n : ℕ) (ω : Ω) := scale n • rem n ω
  let e (n : ℕ) (ω : Ω) := fitted n ω - taylor n ω
  have hSub : Continuous (fun p : P × P => p.1 - p.2) := continuous_fst.sub continuous_snd
  have he : TendstoInMeasure μ e atTop (fun _ => 0) := by
    have h := tendstoInMeasure_continuousAt_const (f := fun p : P × P => p.1 - p.2)
      (tendstoInMeasure_prod_const hFitted hTaylorRem) hSub.continuousAt
    simpa only [e, fitted, taylor, sub_zero] using h
  have hm (n : ℕ) : AEMeasurable (e n) μ := (hMeasFitted n).sub (hMeasTaylor n)
  refine tendstoInDistribution_joint J H (fun n ω => scale n • (target n ω - θ))
    (fun n ω => scale n • (nuisance n ω - η)) l r
    (fun n ω => scale n • moment n ω θ η) e L hFirst ?_ hScore
    (tendstoInMeasure_prod_const he hFirstRem) (fun n => (hm n).prodMk (hMeasFirst n))
  intro n ω
  unfold e fitted taylor
  rw [hTaylor, smul_add, add_sub_cancel_right, smul_add, smul_add, J.map_smul, H.map_smul]

end Econometrics.Estimation.TwoStep
