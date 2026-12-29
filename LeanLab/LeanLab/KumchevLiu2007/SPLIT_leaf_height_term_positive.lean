import LeanLab.KumchevLiu2007.SPLIT_leaf_high_height_zero_free

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open LeanLab.PNTPort.DirichletZF

/-- LEAF. Step one of the height-term positivity argument: the inner logarithm of t is positive once t is at least ten. -/
theorem leaf_height_term_log_t_pos (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log t := by
  exact Real.log_pos (by linarith)

/-- LEAF. Step two of the height-term positivity argument: the logarithm of t is strictly larger than one once t is at least ten. -/
theorem leaf_height_term_one_lt_log_t (t : ℝ) (ht : 10 ≤ t) :
    1 < Real.log t := by
  have ht0 : 0 < t := by linarith
  have he : Real.exp 1 < t := lt_of_lt_of_le Real.exp_one_lt_three (by linarith)
  exact (Real.lt_log_iff_exp_lt ht0).mpr he

/-- LEAF. Step three of the height-term positivity argument: the iterated logarithm of t is positive once t is at least ten. -/
theorem leaf_height_term_log_log_t_pos (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log (Real.log t) := by
  exact Real.log_pos (leaf_height_term_one_lt_log_t t ht)

/-- LEAF. Step four of the height-term positivity argument: the two-thirds power of the logarithm of t is positive once t is at least ten. -/
theorem leaf_height_factor_pos (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log t ^ (2 / 3 : ℝ) := by
  exact Real.rpow_pos_of_pos (leaf_height_term_log_t_pos t ht) _

/-- LEAF. Step five of the height-term positivity argument: the one-third power of the iterated logarithm of t is positive once t is at least ten. -/
theorem leaf_iterated_factor_pos (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  exact Real.rpow_pos_of_pos (leaf_height_term_log_log_t_pos t ht) _

/-- Assembly of the height-term positivity statement from the leaves. -/
theorem leaf_height_term_positive_split (t : ℝ) (ht : 10 ≤ t) : 0 < Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ) :=
  mul_pos (leaf_height_factor_pos t ht) (leaf_iterated_factor_pos t ht)

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
