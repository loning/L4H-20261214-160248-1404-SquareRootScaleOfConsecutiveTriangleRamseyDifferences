import Target
import Ramsey544.GapGrowth
import Ramsey544.RamseyDisproof

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  Ramsey544.sqrt_gap_limit_false_of_growth_subsequence
    (fun n => (E544RamseyNumber n : ℝ)) (by positivity) Ramsey544.ramsey_growth
