/-
Finite summation of the cutoff in the middle frequency bounds for display 4.14.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.DQLemma9Decisions

namespace LeanLab.ExceptionalSet.SquaredCutoff741

open Finset

/-- The sum of the smaller of one and the inverse square profile costs at most four times its cutoff. -/
theorem squared_cutoff_sum (L : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∑ n ∈ range L, min 1 ((r / n) ^ 2) ≤ 4 * r := by
  classical
  let K := ⌈r⌉₊
  have hK : r ≤ (K : ℝ) := Nat.le_ceil _
  have hK' : (K : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ r)).le
  have hp (n : ℕ) : min 1 ((r / n) ^ 2) ≤ (if n ≤ K then (1 : ℝ) else 0) +
      r ^ 2 * (if K < n then 1 / (n : ℝ) ^ 2 else 0) := by
    by_cases h : n ≤ K
    · simpa [h, not_lt.mpr h] using min_le_left (1 : ℝ) ((r / n) ^ 2)
    · simp only [if_neg h, if_pos (Nat.lt_of_not_ge h), zero_add]
      exact (min_le_right _ _).trans_eq (by ring)
  apply (sum_le_sum fun n _ => hp n).trans
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((range L).filter (fun n => n ≤ K)).card ≤ K + 1 := by
    simpa using card_le_card (show (range L).filter (fun n => n ≤ K) ⊆ range (K + 1) from
      fun n hn => mem_range.mpr (by have := (mem_filter.mp hn).2; omega))
  have hrec : 1 / ((K : ℝ) + 1 / 2) ≤ 1 / r := one_div_le_one_div_of_le (by linarith) (by linarith)
  have htail := mul_le_mul_of_nonneg_left ((DQLemma9.partial_inv_sq_l9 K L).trans hrec) (sq_nonneg r)
  have hh : r ^ 2 * (1 / r) = r := by field_simp
  rw [hh] at htail
  have hcr : (((range L).filter (fun n => n ≤ K)).card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard
  linarith

#print axioms squared_cutoff_sum

end LeanLab.ExceptionalSet.SquaredCutoff741
