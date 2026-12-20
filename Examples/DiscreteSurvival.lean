module

public import Econometrics.Statistics.Sampling.DiscreteSurvival
public import Mathlib.Tactic.NormNum

@[expose] public section

open Econometrics.Statistics.DiscreteSurvival

namespace Econometrics.Examples.DiscreteSurvival

/-- Four observed records. The first and last observations are failures tied with
censoring, and the second record is censored before it fails. -/
def records : ℕ → Unit → ℕ × ℕ
  | 0, _ => (0, 0)
  | 1, _ => (2, 1)
  | 2, _ => (2, 3)
  | _, _ => (3, 3)

theorem tied_failure : observe (records 0 ()) = (0, true) := observe_tie 0

theorem survival_after_grid_point_two : estimate records 4 3 () = 3 / 8 := by
  norm_num [estimate, productLimit, fraction, Finset.prod_range_succ, Finset.sum_range_succ,
    Set.indicator_apply, mem_riskSet_iff, mem_eventSet_iff, records]

theorem no_risk_at_four : fraction records (riskSet 4) 4 () = 0 := by
  norm_num [fraction, Finset.sum_range_succ, Set.indicator_apply, mem_riskSet_iff, records]

theorem zero_risk_leaves_estimate_unchanged : estimate records 4 5 () = estimate records 4 4 () :=
  productLimit_zero_risk_step _ _ 4 no_risk_at_four

end Econometrics.Examples.DiscreteSurvival
