module

import Econometrics.Causal.ProxyBridge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A proxy bridge with binary latent confounding
-/

open Econometrics.Identification
open scoped BigOperators

namespace Econometrics.Causal.Examples

private noncomputable def matchingProbability (u v : Bool) : ℝ :=
  if u = v then 3 / 4 else 1 / 4

private noncomputable def binaryLatent : FiniteJointLaw Bool (Bool × Bool) where
  mass u cell := 1 / 2 * matchingProbability u cell.1 * matchingProbability u cell.2
  mass_nonneg := by
    rintro u ⟨x, z⟩
    cases u <;> cases x <;> cases z <;> norm_num [matchingProbability]
  mass_sum := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool, matchingProbability]

/-- The latent state shapes treatment and both proxies. The outcome equals the latent state
under treatment, and is zero under control. -/
private noncomputable def binaryProxy : ProxyModel Bool Bool Bool Bool Bool where
  latent := binaryLatent
  proxyKernel := matchingProbability
  outcomeKernel x u y := if y = (x && u) then 1 else 0
  proxyKernel_nonneg := by
    intro u w
    cases u <;> cases w <;> norm_num [matchingProbability]
  outcomeKernel_nonneg := by
    intro x u y
    cases x <;> cases u <;> cases y <;> norm_num
  proxyKernel_sum := by
    intro u
    cases u <;> norm_num [matchingProbability, Fintype.sum_bool]
  outcomeKernel_sum := by
    intro x u
    cases x <;> cases u <;> norm_num [Fintype.sum_bool]

private def binaryOutcomeValue (y : Bool) : ℝ := if y then 1 else 0

private noncomputable def binaryBridge (w : Bool) : ℝ := if w then 3 / 2 else -(1 / 2)

private theorem binaryProxy_admissible : binaryProxy.AdmissibleAt true := by
  constructor
  · intro f g same
    have trueCell := congrFun same true
    have falseCell := congrFun same false
    norm_num [ProxyModel.latentExpectation, binaryProxy, binaryLatent, matchingProbability,
      FiniteJointLaw.wMass, Fintype.sum_bool] at trueCell falseCell
    funext u
    cases u <;> linarith
  · intro z
    rw [binaryProxy.observed_cellMass_eq_latent]
    cases z <;> norm_num [binaryProxy, binaryLatent, matchingProbability, FiniteJointLaw.wMass,
      Fintype.sum_bool]

private theorem binaryProxy_bridge :
    binaryProxy.observed.proxyExpectation true binaryBridge =
      binaryProxy.observed.outcomeExpectation binaryOutcomeValue true := by
  have latentBridge : binaryProxy.latentProxyExpectation binaryBridge =
      binaryProxy.latentOutcomeExpectation binaryOutcomeValue true := by
    funext u
    cases u <;>
      norm_num [ProxyModel.latentProxyExpectation, ProxyModel.latentOutcomeExpectation, binaryProxy,
        matchingProbability, binaryBridge, binaryOutcomeValue, Fintype.sum_bool]
  funext z
  rw [binaryProxy.proxyExpectation_eq_latent, binaryProxy.outcomeExpectation_eq_latent, latentBridge]

/-- The observed mean among treated units is three quarters. Averaging the bridge over the
observed proxy marginal gives the interventional mean of one half. -/
example :
    (binaryProxy.observed.outcomeJoint (true, true) true +
        binaryProxy.observed.outcomeJoint (true, false) true) /
      (binaryProxy.observed.cellMass (true, true) + binaryProxy.observed.cellMass (true, false)) =
      3 / 4 ∧ binaryProxy.interventionalMean binaryOutcomeValue true = 1 / 2 := by
  constructor
  · rw [binaryProxy.observed_cellMass_eq_latent, binaryProxy.observed_cellMass_eq_latent]
    norm_num [ProxyModel.observed, binaryProxy, binaryLatent, matchingProbability,
      FiniteJointLaw.wMass, Fintype.sum_bool]
  · rw [← binaryProxy.bridgeIntegral_eq_interventionalMean binaryOutcomeValue true binaryBridge
      binaryProxy_admissible binaryProxy_bridge]
    norm_num [ProxyObservation.bridgeIntegral, ProxyModel.observed, binaryProxy, binaryLatent,
      matchingProbability, binaryBridge, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Every admissible model with these observed marginals has the same interventional mean. -/
example :
    PointIdentified (fun m : ProxyModel Bool Bool Bool Bool Bool => m.AdmissibleAt true)
      ProxyModel.observed (fun m => m.interventionalMean binaryOutcomeValue true)
      binaryProxy.observed :=
  binaryProxy.pointIdentified_interventionalMean binaryOutcomeValue true binaryBridge
    binaryProxy_admissible binaryProxy_bridge

end Econometrics.Causal.Examples
