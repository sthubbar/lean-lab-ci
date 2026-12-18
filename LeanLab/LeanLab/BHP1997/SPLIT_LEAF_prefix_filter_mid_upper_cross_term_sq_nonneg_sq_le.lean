/-
Split of the squaring step for ordered nonnegative reals into the ordered
difference, sum nonnegativity, product nonnegativity and difference-of-squares
identity steps.  The assembly combines those leaves without using the sealed
theorem.  The new file adds no definition and leaves every sealed statement
untouched.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the ordered-difference step, deriving nonnegativity of the larger
number minus the smaller number from the order inequality `a ≤ b`. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_nonneg_sub
    (a b : ℝ) (h : a ≤ b) : 0 ≤ b - a := by
  linarith

/-- LEAF: the sum-nonnegativity step, deriving nonnegativity of the sum `b + a`
from nonnegativity of `a` and the order inequality `a ≤ b`. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_nonneg_add
    (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : 0 ≤ b + a := by
  linarith

/-- LEAF: the product step, asserting that the product of two nonnegative real
numbers is nonnegative. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_product_nonneg
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  exact mul_nonneg hx hy

/-- LEAF: the difference-of-squares identity, writing `b ^ 2 - a ^ 2` as the
product `(b - a) * (b + a)`. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_sq_sub_sq
    (a b : ℝ) : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
  ring

/-- Assembly: combine the ordered-difference, nonnegative-sum, product and
difference-of-squares leaves to deduce `a ^ 2 ≤ b ^ 2`. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_split
    (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hsub : 0 ≤ b - a :=
    LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_nonneg_sub a b h
  have hsum : 0 ≤ b + a :=
    LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_nonneg_add a b ha h
  have hprod : 0 ≤ (b - a) * (b + a) :=
    LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_product_nonneg
      (b - a) (b + a) hsub hsum
  have hid : b ^ 2 - a ^ 2 = (b - a) * (b + a) :=
    LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le_sq_sub_sq a b
  linarith

end LeanLab.BHP1997.DecompC165d
