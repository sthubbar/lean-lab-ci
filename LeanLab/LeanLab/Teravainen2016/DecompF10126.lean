import LeanLab.Teravainen2016.SPLIT_display71_half
import LeanLab.Teravainen2016.Transference
import LeanLab.Teravainen2016.Counting

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: For N ≥ 3Q ≥ 3, the argument of the logarithm is at least 1, so the logarithm is nonnegative. -/
theorem LEAF_log_argument_at_least_one (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N) :
    (1 : ℝ) ≤ (N : ℝ) / (3 * Q) := by sorry

/-- LEAF: The real logarithm of a number ≥ 1 is ≥ 0. -/
theorem LEAF_log_nonneg_of_arg_ge_one {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log x := by sorry

/-- LEAF: A nonnegative real number raised to a positive real power is nonnegative. -/
theorem LEAF_rpow_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    0 ≤ x ^ y := by sorry

/-- LEAF: The logarithm term log(N / (3Q))^(3/2) is nonnegative when 3Q ≤ N and Q ≥ 1. -/
theorem LEAF_log_term_nonnegative (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N) :
    0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) := by sorry

/-- LEAF: For any n in the filtered finset, χ(t - n) ≥ 0 because χ is pointwise nonnegative. -/
theorem LEAF_chi_nonneg (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) (t : ℤ) (n : ℕ) :
    0 ≤ χ (t - n) := by sorry

/-- LEAF: The sum of nonnegative terms over a finset is nonnegative. -/
theorem LEAF_sum_nonneg {α : Type*} [AddCommMonoid α] [Preorder α] [OrderedAddCommMonoid α]
    (s : Finset α) (f : α → α) (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∑ x ∈ s, f x := by sorry

/-- LEAF: The filtered sum ∑ n ∈ ((half N).filter (fun n => Good (W * (n : ℤ) + b))).filter (fun n => n % Q = c₀), χ (t - n) is nonnegative. -/
theorem LEAF_filtered_sum_nonnegative
    (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N)
    (W b : ℤ) (c₀ : ℕ) (t : ℤ) (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) :
    0 ≤ ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) := by sorry

/-- LEAF: The product of two nonnegative real numbers is nonnegative. -/
theorem LEAF_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b := by sorry

/-- Assembly theorem: the right side of display (7.1) is nonnegative when χ ≥ 0, 3Q ≤ N, Q ≥ 1. -/
theorem leaf_display71_half_right_nonnegative_F10126
    (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N)
    (W b : ℤ) (c₀ : ℕ) (t : ℤ) (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) :
    0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n) := by
  have h₁ : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) := LEAF_log_term_nonnegative N Q hQ hQN
  have h₂ : 0 ≤ ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter (fun n => n % Q = c₀), χ (t - n) :=
    LEAF_filtered_sum_nonnegative N Q hQ hQN W b c₀ t χ hχ
  have h₃ : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter (fun n => n % Q = c₀), χ (t - n) :=
    LEAF_mul_nonneg h₁ h₂
  exact h₃

end LeanLab.Teravainen2016