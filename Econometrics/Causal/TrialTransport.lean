module

public import Econometrics.Causal.FinitePolicy
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Trial transport and counterfactual distributions

Trial participation, factual randomization and the target covariate law
enter at different steps in the argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Econometrics.Identification
open scoped BigOperators ENNReal

namespace Econometrics.Causal.TrialTransport

section Trial

variable {X A Y U : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype U]

/-- A recruitment-frame law and a separately sampled target population. -/
structure Model (X A Y U : Type*) [Fintype X] [Fintype A] [Fintype U] where
  source : FinitePolicy.Model (X × Bool) A Y U
  target : X → U → ℝ
  nonneg : ∀ x u, 0 ≤ target x u
  normalized : (∑ x, ∑ u, target x u) = 1

namespace Model

/-- The observed experiment records trial outcomes only for participants and the
covariate margin of the separate target law. -/
noncomputable def observed (p : Model X A Y U) :
    (X → A → Y → ℝ) × (X → ℝ) :=
  (fun x a y => p.source.observed (x, true) a y, fun x => ∑ u, p.target x u)

/-- A potential-outcome moment under the target distribution, restricted to a stratum. -/
def targetMoment (p : Model X A Y U) (f : Y → ℝ) (x : X) (a : A) : ℝ :=
  ∑ u, p.target x u * f (p.source.response u a)

/-- Randomization in the participant cohort gives conditional independence of
the assigned arm and the full response type. -/
def TrialRandomized (p : Model X A Y U) : Prop :=
  ∀ x a u, p.source.mass (x,true) a u * FinitePolicy.Model.stratumMass p.observed.1 x =
    (∑ b, p.source.mass (x,true) b u) * FinitePolicy.Model.actionMass p.observed.1 x a

/-- Conditional mean generalizability from participants to target strata. -/
def Generalizable (p : Model X A Y U) (f : Y → ℝ) (a : A) : Prop :=
  ∀ x, p.targetMoment f x a * FinitePolicy.Model.stratumMass p.observed.1 x =
    p.source.potentialMoment f (x,true) a * p.observed.2 x

/-- Target strata must occur among the participants, including the relevant arm. -/
def Overlap (p : Model X A Y U) (a : A) : Prop :=
  ∀ x, 0 < p.observed.2 x →
    0 < FinitePolicy.Model.stratumMass p.observed.1 x ∧
    0 < FinitePolicy.Model.actionMass p.observed.1 x a

theorem randomized_law (p : Model X A Y U) (hR : p.TrialRandomized) (x : X) (a : A) (y : Y) :
    p.observed.1 x a y * FinitePolicy.Model.stratumMass p.observed.1 x =
      p.source.potentialCell (x,true) a y * FinitePolicy.Model.actionMass p.observed.1 x a := by
  classical
  let hit (u : U) : ℝ := if p.source.response u a = y then 1 else 0
  have hh (b : A) : p.source.responseCell (x,true) b a y =
      ∑ u, p.source.mass (x,true) b u * hit u := by
    simp [FinitePolicy.Model.responseCell, hit, mul_ite]
  change p.source.responseCell (x,true) a a y * _ = _ 
  unfold FinitePolicy.Model.potentialCell
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul, ← Finset.sum_mul]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hu := hR x a u
  calc
    _ = (p.source.mass (x,true) a u * FinitePolicy.Model.stratumMass p.observed.1 x) * hit u := by ring
    _ = _ := by rw [hu]; ring

/-- Randomization of the response type implies mean exchangeability in the trial. -/
theorem randomized_moment (p : Model X A Y U) (hR : p.TrialRandomized)
    (f : Y → ℝ) (x : X) (a : A) :
    FinitePolicy.Model.factualMoment p.observed.1 f x a * FinitePolicy.Model.stratumMass p.observed.1 x =
      p.source.potentialMoment f (x,true) a * FinitePolicy.Model.actionMass p.observed.1 x a := by
  unfold FinitePolicy.Model.factualMoment FinitePolicy.Model.potentialMoment
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (p.observed.1 x a y * FinitePolicy.Model.stratumMass p.observed.1 x) * f y := by ring
    _ = _ := by rw [p.randomized_law hR x a y]; ring

/-- The arm mean in the separate target population. -/
def targetMean (p : Model X A Y U) (f : Y → ℝ) (a : A) : ℝ := ∑ x, p.targetMoment f x a

/-- Transport by standardizing trial arm means to the target covariate law. -/
noncomputable def standardized (obs : (X → A → Y → ℝ) × (X → ℝ))
    (f : Y → ℝ) (a : A) : ℝ :=
  ∑ x, obs.2 x * (FinitePolicy.Model.factualMoment obs.1 f x a /
    FinitePolicy.Model.actionMass obs.1 x a)

theorem targetMean_eq_standardized (p : Model X A Y U) (f : Y → ℝ) (a : A)
    (hR : p.TrialRandomized) (hG : p.Generalizable f a) (hO : p.Overlap a) :
    p.targetMean f a = standardized p.observed f a := by
  unfold targetMean standardized
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < p.observed.2 x
  · have ⟨hs,ha⟩ := hO x hx
    have hratio : p.source.potentialMoment f (x,true) a /
        FinitePolicy.Model.stratumMass p.observed.1 x =
      FinitePolicy.Model.factualMoment p.observed.1 f x a /
        FinitePolicy.Model.actionMass p.observed.1 x a :=
      (div_eq_div_iff hs.ne' ha.ne').mpr (p.randomized_moment hR f x a).symm
    calc
      _ = p.observed.2 x * (p.source.potentialMoment f (x,true) a /
          FinitePolicy.Model.stratumMass p.observed.1 x) := by
        rw [← mul_div_assoc]
        exact (eq_div_iff hs.ne').mpr ((hG x).trans (mul_comm _ _))
      _ = _ := by rw [hratio]
  · have hz : p.observed.2 x = 0 :=
      le_antisymm (le_of_not_gt hx) (Finset.sum_nonneg fun u _ => p.nonneg x u)
    have hz' (u : U) : p.target x u = 0 := by
      classical
      apply le_antisymm _ (p.nonneg x u)
      exact hz ▸ Finset.single_le_sum (s := Finset.univ) (fun t _ => p.nonneg x t)
        (Finset.mem_univ u)
    simp [targetMoment, hz, hz']

/-- The two observed samples determine the transported target mean. -/
theorem pointIdentified_targetMean (p : Model X A Y U) (f : Y → ℝ) (a : A)
    (hR : p.TrialRandomized) (hG : p.Generalizable f a) (hO : p.Overlap a) :
    PointIdentified (fun q : Model X A Y U =>
      q.TrialRandomized ∧ q.Generalizable f a ∧ q.Overlap a)
      observed (fun q => q.targetMean f a) p.observed := by
  refine pointIdentified_of_constant p ⟨hR,hG,hO⟩ rfl
    (t := standardized p.observed f a) ?_
  intro q hq heq
  rw [q.targetMean_eq_standardized f a hq.1 hq.2.1 hq.2.2, heq]

end Model
end Trial

section Distribution

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The counterfactual law induced by a fixed conditional outcome kernel and a
target covariate distribution. -/
noncomputable def counterfactual (Q : Measure X) (K : Kernel X Y) : Measure Y :=
  (Q ⊗ₘ K).map Prod.snd

/-- Every measurable event's counterfactual probability is an average of the
source conditional law over the target covariates. -/
theorem counterfactual_apply (Q : Measure X) [SFinite Q] (K : Kernel X Y)
    [IsSFiniteKernel K] {s : Set Y} (hs : MeasurableSet s) :
    counterfactual Q K s = ∫⁻ x, K x s ∂Q := by
  unfold counterfactual
  rw [Measure.map_apply measurable_snd hs]
  have hset : Prod.snd ⁻¹' s = (Set.univ : Set X) ×ˢ s := by ext z; simp
  rw [hset]
  rw [Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ]

/-- The covariate Radon–Nikodym derivative reweights the observed joint law
to give the counterfactual response probability. -/
theorem counterfactual_eq_density_weighted (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Q ≪ P)
    (K : Kernel X Y) [IsMarkovKernel K] {s : Set Y} (hs : MeasurableSet s) :
    counterfactual Q K s =
      ∫⁻ z, Q.rnDeriv P z.1 * s.indicator (fun _ => (1 : ℝ≥0∞)) z.2 ∂(P ⊗ₘ K) := by
  rw [counterfactual_apply Q K hs]
  have hρ : Measurable (Q.rnDeriv P) := Measure.measurable_rnDeriv _ _
  have hi : Measurable (s.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hs
  have hf : Measurable (fun z : X × Y =>
      Q.rnDeriv P z.1 * s.indicator (fun _ => (1 : ℝ≥0∞)) z.2) :=
    (hρ.comp measurable_fst).mul (hi.comp measurable_snd)
  rw [Measure.lintegral_compProd hf]
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q P h]
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ (K.measurable_coe hs)]
  congr 1
  funext x
  change Q.rnDeriv P x * K x s =
    ∫⁻ b, Q.rnDeriv P x * s.indicator (fun _ => (1 : ℝ≥0∞)) b ∂(K x)
  rw [lintegral_const_mul _ hi]
  have hOne := lintegral_indicator_one (μ := K x) hs
  change (∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) b ∂(K x)) = _ at hOne
  rw [hOne]

end Distribution
end Econometrics.Causal.TrialTransport
