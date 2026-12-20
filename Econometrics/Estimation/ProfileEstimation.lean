module

public import Econometrics.Estimation.Profile
public import Econometrics.Estimation.MinimizerSet
public import Econometrics.Estimation.QuadraticProfile

/-!
# Profile estimation

Import this module for deterministic bounds, consistency in distance to a
minimizer set and the weighted quadratic dual. Use the three constituent
modules independently for a smaller dependency set. The direction of the
outer and inner optimizations is fixed throughout.
-/
