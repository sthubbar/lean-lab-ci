/-
Split of the finite base `leaf_finite_base` in this folder: for every natural n from 17
through 999, n / log n is less than the prime counting function of n. Four range leaves cover
the finite interval and the assembly joins them without the target.
-/
import LeanLab.ChebyshevExplicit.SPLIT_rs_pi_gt_div_log

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- LEAF: the lowest range of the finite base, one inequality for every natural n from 17
through 99. -/
theorem leaf_finite_base_low (n : ℕ) (hn : 17 ≤ n) (hn99 : n ≤ 99) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the second range of the finite base, one inequality for every natural n from 100
through 299. -/
theorem leaf_finite_base_mid_low (n : ℕ) (hn100 : 100 ≤ n) (hn299 : n ≤ 299) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the third range of the finite base, one inequality for every natural n from 300
through 599. -/
theorem leaf_finite_base_mid_high (n : ℕ) (hn300 : 300 ≤ n) (hn599 : n ≤ 599) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the highest range of the finite base, one inequality for every natural n from 600
through 999. -/
theorem leaf_finite_base_high (n : ℕ) (hn600 : 600 ≤ n) (hn999 : n ≤ 999) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  sorry

/-- Assembly of the split: the target statement of `leaf_finite_base` from the four range
leaves above, without the parent. -/
theorem leaf_finite_base_split (n : ℕ) (hn : 17 ≤ n) (hsmall : n < 1000) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases h1 : n ≤ 99
  · exact leaf_finite_base_low n hn h1
  · have h100 : 100 ≤ n := by omega
    by_cases h2 : n ≤ 299
    · exact leaf_finite_base_mid_low n h100 h2
    · have h300 : 300 ≤ n := by omega
      by_cases h3 : n ≤ 599
      · exact leaf_finite_base_mid_high n h300 h3
      · have h600 : 600 ≤ n := by omega
        exact leaf_finite_base_high n h600 (by omega)

end LeanLab.ChebyshevExplicit.Novelty1615
