import LeanLab.KumchevLiu2007.SPLIT_leaf_high_height_zero_free

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open LeanLab.PNTPort.DirichletZF

/-- LEAF. First step: a positive natural modulus is at least one as a real
number. -/
theorem leaf_conductor_q_ge_one (q : ℕ) [NeZero q] : (1 : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast NeZero.one_le

/-- LEAF. Second step: the logarithm of a positive natural modulus is
nonnegative. -/
theorem leaf_conductor_log_q_nonneg (q : ℕ) [NeZero q] : 0 ≤ Real.log (q : ℝ) := by
  have h : (1 : ℝ) ≤ (q : ℝ) := leaf_conductor_q_ge_one q
  exact Real.log_nonneg_of_one_le h

/-- LEAF. Third step: the logarithm of two is strictly positive. -/
theorem leaf_conductor_log_two_pos : 0 < Real.log 2 := by
  exact Real.log_pos_of_one_lt (by norm_num)

/-- LEAF. Fourth step: the logarithm of the product of two and the modulus
splits as the sum of the two logarithms. -/
theorem leaf_conductor_log_two_mul_q (q : ℕ) [NeZero q] :
    Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) := by
  have hq : 0 < (q : ℝ) := by
    have h : 1 ≤ (q : ℝ) := leaf_conductor_q_ge_one q
    linarith
  have h₂ : 0 < (2 : ℝ) := by norm_num
  rw [Real.log_mul h₂ hq]
  <;> norm_num

/-- Assembly of the split statement from the four leaves. -/
theorem leaf_conductor_term_positive_split (q : ℕ) [NeZero q] : 0 < Real.log (2 * (q : ℝ)) := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := leaf_conductor_q_ge_one q
  have hlogq : 0 ≤ Real.log (q : ℝ) := leaf_conductor_log_q_nonneg q
  have hlog2 : 0 < Real.log 2 := leaf_conductor_log_two_pos
  have hsplit : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
    leaf_conductor_log_two_mul_q q
  linarith


end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
