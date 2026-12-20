module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-!
# Principal strata for outcomes observed after selection
-/

@[expose] public section

open scoped BigOperators

namespace Econometrics.Causal.PrincipalStrata

/-- The potential selection statuses and outcomes of a randomized population.
Random assignment uses its same response-type weights in each arm. -/
structure Population (U : Type*) [Fintype U] where
  mass : U → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  normalized : (∑ u, mass u) = 1
  selected : U → Bool → Bool
  outcome : U → Bool → ℝ

namespace Population

variable {U : Type*} [Fintype U]

def stratum (p : Population U) (u : U) : Bool × Bool := (p.selected u false, p.selected u true)

/-- Both potential selection statuses specify which units enter the contrast. -/
noncomputable def stratumEffect (p : Population U) (s : Bool × Bool) : ℝ :=
  (∑ u, if p.stratum u = s then p.mass u * (p.outcome u true - p.outcome u false) else 0) /
    (∑ u, if p.stratum u = s then p.mass u else 0)

/-- Conditioning on selection in just the observed arm gives an arm-specific population. -/
noncomputable def observedSelectedMean (p : Population U) (a : Bool) : ℝ :=
  (∑ u, if p.selected u a then p.mass u * p.outcome u a else 0) /
    (∑ u, if p.selected u a then p.mass u else 0)

noncomputable def observedSelectedContrast (p : Population U) : ℝ :=
  p.observedSelectedMean true - p.observedSelectedMean false

end Population
end Econometrics.Causal.PrincipalStrata
