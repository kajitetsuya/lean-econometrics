module

public import Econometrics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

@[expose] public section

namespace Econometrics.Examples.Filtering

open Econometrics.Statistics

/-- Static two-state model observed through a symmetric noisy binary signal. -/
noncomputable def binary : HiddenMarkov (Fin 2) (Fin 2) where
  prior := fun _ ↦ 1 / 2
  transition := fun i j ↦ if i = j then 1 else 0
  emission := fun j y ↦ if j = y then 3 / 4 else 1 / 4
  prior_nonneg := by intro i; norm_num
  transition_nonneg := by intro i j; split <;> norm_num
  emission_nonneg := by intro j y; split <;> norm_num
  sum_prior := by norm_num [Fin.sum_univ_two]
  sum_transition := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  sum_emission := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]

theorem binary_posterior : binary.posterior [0] 0 = 3 / 4 := by
  norm_num [HiddenMarkov.posterior, HiddenMarkov.likelihood, HiddenMarkov.forward,
    HiddenMarkov.step, binary, Fin.sum_univ_two]

theorem binary_likelihood : binary.likelihood [0, 0] = 5 / 16 := by
  norm_num [HiddenMarkov.likelihood, HiddenMarkov.forward, HiddenMarkov.step, binary,
    Fin.sum_univ_two]

private noncomputable def deterministicEmission : HiddenMarkov (Fin 2) (Fin 2) :=
  { binary with
    emission := fun _ y => if y = 0 then 1 else 0
    emission_nonneg := by intro i y; split <;> norm_num
    sum_emission := by intro i; norm_num [Fin.sum_univ_two] }

/-- With only signal zero possible, observing one gives an impossible
prefix that remains impossible even after a subsequent zero. -/
example : deterministicEmission.likelihood [0, 1] = 0 := by
  apply deterministicEmission.likelihood_cons_eq_zero_of_likelihood_eq_zero [1] 0
  norm_num [HiddenMarkov.likelihood, HiddenMarkov.forward, HiddenMarkov.step,
    deterministicEmission, binary, Fin.sum_univ_two]

/-- With a standard normal initial state, coefficient one half and independent
standard normal transition noise, the next state has variance five quarters. -/
theorem stable_prediction :
    HasLaw (fun ω : ℝ × ℝ ↦ (1 / 2 : ℝ) * ω.1 + ω.2)
      (gaussianReal 0 (5 / 4)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let G := gaussianReal 0 1
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) G (G.prod G) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  have hW : HasLaw (Prod.snd : ℝ × ℝ → ℝ) G (G.prod G) :=
    ⟨measurable_snd.aemeasurable, by simp⟩
  have hI : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[G.prod G] Prod.snd := by
    change (fun ω : ℝ × ℝ => id ω.1) ⟂ᵢ[G.prod G] (fun ω => id ω.2)
    exact indepFun_prod (μ := G) (ν := G) (X := id) (Y := id) measurable_id measurable_id
  have hv : ((1 / 2 : ℝ) ^ 2).toNNReal * 1 + 1 = 5 / 4 := by
    apply NNReal.eq
    norm_num [Real.coe_toNNReal _ (sq_nonneg (1 / 2 : ℝ))]
  simpa only [mul_zero, hv] using ScalarKalman.predict_gaussian (a := (1 / 2 : ℝ)) hX hW hI

private abbrev ResetSample := Fin 2 → ℝ × ℝ

private noncomputable def standard : Measure ℝ := gaussianReal 0 1

private instance : IsProbabilityMeasure standard := by unfold standard; infer_instance

private noncomputable def resetExperiment : Measure ResetSample :=
  Measure.pi (fun _ : Fin 2 => standard.prod standard)

private instance : IsProbabilityMeasure resetExperiment := by
  unfold resetExperiment
  infer_instance

/-- In two reset periods with independent standard Gaussian disturbances
and unit measurement loading, the actual observation likelihood is
the product of two centered variance-two Gaussian densities. -/
private theorem two_period_reset_likelihood :
    resetExperiment.map (fun (ω : ResetSample) i => (ω i).1 + (ω i).2) =
      Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).withDensity (gaussianPDF 0 2)) := by
  let W (i : Fin 2) (ω : ResetSample) := (ω i).1
  let V (i : Fin 2) (ω : ResetSample) := (ω i).2
  have hEval (i : Fin 2) : MeasurePreserving (fun ω : ResetSample => ω i)
      resetExperiment (standard.prod standard) :=
    measurePreserving_eval (fun _ : Fin 2 => standard.prod standard) i
  have hW (i : Fin 2) : HasLaw (W i) standard resetExperiment := by
    refine ⟨(measurable_fst.comp (hEval i).measurable).aemeasurable, ?_⟩
    change resetExperiment.map (Prod.fst ∘ fun ω : ResetSample => ω i) = standard
    rw [← Measure.map_map measurable_fst (hEval i).measurable, (hEval i).map_eq]
    simp
  have hV (i : Fin 2) : HasLaw (V i) standard resetExperiment := by
    refine ⟨(measurable_snd.comp (hEval i).measurable).aemeasurable, ?_⟩
    change resetExperiment.map (Prod.snd ∘ fun ω : ResetSample => ω i) = standard
    rw [← Measure.map_map measurable_snd (hEval i).measurable, (hEval i).map_eq]
    simp
  have hwithin (i : Fin 2) : W i ⟂ᵢ[resetExperiment] V i := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hW i).aemeasurable (hV i).aemeasurable).2
    rw [(hW i).map_eq, (hV i).map_eq]
    exact (hEval i).map_eq
  have hacross : iIndepFun (fun i ω => (W i ω,V i ω)) resetExperiment :=
    iIndepFun_pi (μ := fun _ : Fin 2 => standard.prod standard) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have hvar : ((1 : ℝ) ^ 2).toNNReal * 1 + 1 = (2 : NNReal) := by
    apply NNReal.eq
    norm_num [Real.coe_toNNReal _ (sq_nonneg (1 : ℝ))]
  have hs (_ : Fin 2) : ((1 : ℝ) ^ 2).toNNReal * 1 + 1 ≠ (0 : NNReal) := by rw [hvar]; norm_num
  have h := (ScalarKalman.reset_state_space_law (W := W) (V := V)
    (q := fun _ => 1) (r := fun _ => 1) 1 hW hV hwithin hacross hs).1
  change resetExperiment.map (fun ω i => (1 : ℝ) * (ω i).1 + (ω i).2) =
    Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).withDensity
      (gaussianPDF 0 (((1 : ℝ) ^ 2).toNNReal * 1 + 1))) at h
  rw [hvar] at h
  simpa only [one_mul] using h

#print axioms HiddenMarkov.forward_eq_pathSum
#print axioms HiddenMarkov.likelihood_eq_pathSum
#print axioms HiddenMarkov.posterior_eq_pathBayes
#print axioms HiddenMarkov.likelihood_eq_incrementProduct
#print axioms binary_posterior
#print axioms ScalarKalman.estimate_minimizes
#print axioms ScalarKalman.residual_variance
#print axioms ScalarKalman.residual_independent
#print axioms ScalarKalman.gaussian_update_joint
#print axioms ScalarKalman.gaussian_update_at
#print axioms ScalarKalman.finite_innovation_law
#print axioms ScalarKalman.reset_state_space_law
#print axioms ScalarKalman.reset_state_space_disintegration
#print axioms stable_prediction
#print axioms two_period_reset_likelihood

end Econometrics.Examples.Filtering

