import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.MeasureTheory.Measure.Basic

namespace LeanLab.BHP1997.DecompF8732
open Classical
open scoped BigOperators
open MeasureTheory

/-- LEAF The maximum comparison step: a real number is at most its maximum with one,
including for negative and large values. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_le_max
    (C₀ : ℝ) : C₀ ≤ max C₀ 1 := by
  exact le_max_left _ _

/-- LEAF The gap nonnegativity step: a number bounded above by its maximum with one has
nonnegative gap `max C₀ 1 - C₀`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_gap_nonneg
    (C₀ : ℝ) (h : C₀ ≤ max C₀ 1) : 0 ≤ max C₀ 1 - C₀ := by
  exact sub_nonneg.mpr h

/-- LEAF The product nonnegativity step: the product of a nonnegative gap and a
nonnegative real factor is nonnegative, including the zero factor case. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_gap_mul_nonneg
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ a * t := by
  exact mul_nonneg ha ht

/-- LEAF The distributive reassociation identity: adding the gap multiple to `C₀ * t`
recovers `max C₀ 1 * t` for every real constant and factor `t`. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_add_gap_eq
    (C₀ t : ℝ) : C₀ * t + (max C₀ 1 - C₀) * t = max C₀ 1 * t := by
  calc
    C₀ * t + (max C₀ 1 - C₀) * t
        = C₀ * t + (max C₀ 1 * t - C₀ * t) := by
          simpa [mul_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    _ = max C₀ 1 * t := by
          simp [mul_sub, mul_add, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
                mul_comm, mul_left_comm, mul_assoc]

/-- The order-step inequality assembled from the maximum comparison, gap
nonnegativity, product nonnegativity and distributive identity leaves. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_split
    (C₀ t : ℝ) (ht : 0 ≤ t) :
    C₀ * t ≤ max C₀ 1 * t := by
  have h₁ := LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_le_max C₀
  have h₂ := LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_gap_nonneg C₀ h₁
  have h₃ :=
    LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_gap_mul_nonneg
      (max C₀ 1 - C₀) t h₂ ht
  calc
    C₀ * t ≤ C₀ * t + (max C₀ 1 - C₀) * t := le_add_of_nonneg_right h₃
    _ = max C₀ 1 * t :=
      LEAF_f8732_principal_upper_window_first_constant_relax_le_max_mul_add_gap_eq C₀ t

end LeanLab.BHP1997.DecompF8732
