module

public import Econometrics.Identification.ConditionalMoments
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Identification by a finite proxy bridge

This generative specialization of Miao, Geng and Tchetgen Tchetgen (2018, Theorem 1)
allows the joint law of the latent state, treatment and treatment-side proxy to be arbitrary.
Given them, the two remaining kernels generate the outcome and the outcome-side proxy
independently. The proxy kernel uses only the latent state. The outcome kernel uses that state
and the treatment, and the intervention at `x` uses the same kernel with the marginal latent law.
-/

@[expose] public section

open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal

variable {U X Z W Y : Type*} [Fintype U] [Fintype X] [Fintype Z] [Fintype W] [Fintype Y]

/-- A finite latent model with an observational assignment mechanism and stable response and
outcome-side proxy kernels. -/
structure ProxyModel (U X Z W Y : Type*) [Fintype U] [Fintype X] [Fintype Z] [Fintype W]
    [Fintype Y] where
  latent : FiniteJointLaw U (X × Z)
  proxyKernel : U → W → ℝ
  outcomeKernel : X → U → Y → ℝ
  proxyKernel_nonneg : ∀ u w, 0 ≤ proxyKernel u w
  outcomeKernel_nonneg : ∀ x u y, 0 ≤ outcomeKernel x u y
  proxyKernel_sum : ∀ u, (∑ w, proxyKernel u w) = 1
  outcomeKernel_sum : ∀ x u, (∑ y, outcomeKernel x u y) = 1

/-- The pair of observable marginals sufficient for proxy adjustment. -/
structure ProxyObservation (X Z W Y : Type*) where
  proxyJoint : X × Z → W → ℝ
  outcomeJoint : X × Z → Y → ℝ

namespace ProxyObservation

variable (observed : ProxyObservation X Z W Y)

/-- The probability mass of a treatment and treatment-side proxy cell. -/
def cellMass (cell : X × Z) : ℝ :=
  ∑ w, observed.proxyJoint cell w

/-- Conditional mean of a proposed bridge within each treatment and proxy cell. -/
noncomputable def proxyExpectation (x : X) (h : W → ℝ) (z : Z) : ℝ :=
  (∑ w, observed.proxyJoint (x, z) w * h w) / observed.cellMass (x, z)

/-- Conditional outcome mean within each treatment and proxy cell. -/
noncomputable def outcomeExpectation (value : Y → ℝ) (x : X) (z : Z) : ℝ :=
  (∑ y, observed.outcomeJoint (x, z) y * value y) / observed.cellMass (x, z)

/-- The observed marginal mean of a bridge function. -/
def bridgeIntegral (h : W → ℝ) : ℝ :=
  ∑ w, (∑ cell, observed.proxyJoint cell w) * h w

end ProxyObservation

namespace ProxyModel

variable (model : ProxyModel U X Z W Y)

/-- Full joint mass under the observational assignment mechanism. -/
def fullMass (u : U) (cell : X × Z) (w : W) (y : Y) : ℝ :=
  model.latent.mass u cell * model.proxyKernel u w * model.outcomeKernel cell.1 u y

theorem fullMass_nonneg (u : U) (cell : X × Z) (w : W) (y : Y) :
    0 ≤ model.fullMass u cell w y :=
  mul_nonneg (mul_nonneg (model.latent.mass_nonneg u cell) (model.proxyKernel_nonneg u w))
    (model.outcomeKernel_nonneg cell.1 u y)

private theorem sum_fullMass_outcome (u : U) (cell : X × Z) (w : W) :
    (∑ y, model.fullMass u cell w y) = model.latent.mass u cell * model.proxyKernel u w := by
  simp only [fullMass, ← Finset.mul_sum, model.outcomeKernel_sum, mul_one]

private theorem sum_fullMass_proxy (u : U) (cell : X × Z) (y : Y) :
    (∑ w, model.fullMass u cell w y) = model.latent.mass u cell * model.outcomeKernel cell.1 u y := by
  calc
    _ = ∑ w, (model.latent.mass u cell * model.outcomeKernel cell.1 u y) * model.proxyKernel u w := by
      exact Finset.sum_congr rfl fun w _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, model.proxyKernel_sum, mul_one]

theorem fullMass_sum : (∑ u, ∑ cell, ∑ w, ∑ y, model.fullMass u cell w y) = 1 := by
  simpa only [model.sum_fullMass_outcome, ← Finset.mul_sum, model.proxyKernel_sum, mul_one]
    using model.latent.mass_sum

/-- The observed summary, obtained by marginalizing the full observational law. -/
def observed : ProxyObservation X Z W Y where
  proxyJoint cell w := ∑ u, model.latent.mass u cell * model.proxyKernel u w
  outcomeJoint cell y := ∑ u, model.latent.mass u cell * model.outcomeKernel cell.1 u y

theorem observed_proxyJoint_eq_sum (cell : X × Z) (w : W) :
    model.observed.proxyJoint cell w = ∑ u, ∑ y, model.fullMass u cell w y := by
  simp only [observed, model.sum_fullMass_outcome]

theorem observed_outcomeJoint_eq_sum (cell : X × Z) (y : Y) :
    model.observed.outcomeJoint cell y = ∑ u, ∑ w, model.fullMass u cell w y := by
  simp only [observed, model.sum_fullMass_proxy]

theorem observed_cellMass_eq_latent (cell : X × Z) :
    model.observed.cellMass cell = model.latent.wMass cell := by
  change (∑ w, ∑ u, model.latent.mass u cell * model.proxyKernel u w) =
    ∑ u, model.latent.mass u cell
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, model.proxyKernel_sum, mul_one]

/-- Conditional mean of a latent-state function given treatment and the treatment-side proxy. -/
noncomputable def latentExpectation (x : X) (f : U → ℝ) (z : Z) : ℝ :=
  (∑ u, model.latent.mass u (x, z) * f u) / model.latent.wMass (x, z)

/-- Conditional bridge mean given the latent state. -/
def latentProxyExpectation (h : W → ℝ) (u : U) : ℝ :=
  ∑ w, model.proxyKernel u w * h w

/-- The outcome mean at a fixed intervention within a latent state. -/
def latentOutcomeExpectation (value : Y → ℝ) (x : X) (u : U) : ℝ :=
  ∑ y, model.outcomeKernel x u y * value y

/-- The intervention keeps the marginal latent law and sets treatment to `x`. -/
def interventionalMean (value : Y → ℝ) (x : X) : ℝ :=
  ∑ u, model.latent.zMass u * model.latentOutcomeExpectation value x u

private theorem sum_mixture_mul {V : Type*} [Fintype V]
    (mass : U → ℝ) (kernel : U → V → ℝ) (f : V → ℝ) :
    (∑ v, (∑ u, mass u * kernel u v) * f v) =
      ∑ u, mass u * ∑ v, kernel u v * f v := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Observed bridge averaging factors through the latent proxy and posterior means. -/
theorem proxyExpectation_eq_latent (x : X) (h : W → ℝ) (z : Z) :
    model.observed.proxyExpectation x h z =
      model.latentExpectation x (model.latentProxyExpectation h) z := by
  rw [ProxyObservation.proxyExpectation, model.observed_cellMass_eq_latent]
  unfold observed latentExpectation latentProxyExpectation
  rw [sum_mixture_mul]

/-- Observed outcome averaging factors through the latent outcome and posterior means. -/
theorem outcomeExpectation_eq_latent (value : Y → ℝ) (x : X) (z : Z) :
    model.observed.outcomeExpectation value x z =
      model.latentExpectation x (model.latentOutcomeExpectation value x) z := by
  rw [ProxyObservation.outcomeExpectation, model.observed_cellMass_eq_latent]
  unfold observed latentExpectation latentOutcomeExpectation
  rw [sum_mixture_mul]

private theorem bridgeIntegral_eq_latent (h : W → ℝ) :
    model.observed.bridgeIntegral h = ∑ u, model.latent.zMass u * model.latentProxyExpectation h u := by
  change (∑ w, (∑ cell, ∑ u, model.latent.mass u cell * model.proxyKernel u w) * h w) =
    ∑ u, (∑ cell, model.latent.mass u cell) * ∑ w, model.proxyKernel u w * h w
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (X × Z)))
    (t := (Finset.univ : Finset U)), ← Finset.sum_mul]
  exact sum_mixture_mul _ _ _

/-- Completeness on all latent states and positive mass in each proxy cell at `x`. -/
def AdmissibleAt (x : X) : Prop :=
  Function.Injective (model.latentExpectation x) ∧ ∀ z, 0 < model.observed.cellMass (x, z)

/-- Every observed bridge solution integrates to the same interventional mean. -/
theorem bridgeIntegral_eq_interventionalMean (value : Y → ℝ) (x : X) (h : W → ℝ)
    (admissible : model.AdmissibleAt x)
    (bridge : model.observed.proxyExpectation x h = model.observed.outcomeExpectation value x) :
    model.observed.bridgeIntegral h = model.interventionalMean value x := by
  have latentBridge : model.latentProxyExpectation h = model.latentOutcomeExpectation value x := by
    apply admissible.1
    funext z
    rw [← model.proxyExpectation_eq_latent, ← model.outcomeExpectation_eq_latent, bridge]
  rw [model.bridgeIntegral_eq_latent, latentBridge, interventionalMean]

/-- A bridge at an attained observed summary point identifies the interventional mean. -/
theorem pointIdentified_interventionalMean (value : Y → ℝ) (x : X) (h : W → ℝ)
    (admissible : model.AdmissibleAt x)
    (bridge : model.observed.proxyExpectation x h = model.observed.outcomeExpectation value x) :
    PointIdentified (fun m : ProxyModel U X Z W Y => m.AdmissibleAt x) observed
      (fun m => m.interventionalMean value x) model.observed := by
  apply pointIdentified_of_constant model admissible rfl (t := model.observed.bridgeIntegral h)
  intro candidate hc observed_eq
  have candidateBridge :
      candidate.observed.proxyExpectation x h = candidate.observed.outcomeExpectation value x := by
    simpa only [observed_eq] using bridge
  rw [← candidate.bridgeIntegral_eq_interventionalMean value x h hc candidateBridge, observed_eq]

end ProxyModel

end Econometrics.Causal
