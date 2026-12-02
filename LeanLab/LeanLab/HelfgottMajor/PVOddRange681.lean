import LeanLab.HelfgottMajor.PVOddTrunc1122
import LeanLab.HelfgottMajor.PVLemmas1122
import LeanLab.HelfgottMajor.PVCases1122

/-!
The proved bounded modulus part of Pomerance 2011 Theorem 1, odd case.
Source pages 3 and 9 and Frolenkov 1107.0381 pages 9 and 10, displays 12 to 22.
The cutoff one thousand is the range of the proved remainder estimate.
The general large modulus truncation statement remains open.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PVOddRange681
open Real Finset

/-- The full length finite character bound supplies the truncation statement
when the modulus is between seven and one thousand. -/
theorem odd_truncated_of_le_thousand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq7 : 7 ≤ q) (hQ : q ≤ 1000) (hodd : χ (-1) ≠ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ M N : ℕ,
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ m ∈ Icc 1 H,
          |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m +
        (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H))  := by
  refine ⟨(q - 1) / 2, by omega, fun M N => ?_⟩
  have a := PVOddTrunc1122.odd_full_bound χ hχ hq7 hodd M N
  have b := PVOddTrunc1122.remainder_ge_one hq7 hQ
  linarith

/-- Pomerance Theorem 1, odd case, restricted to moduli at most one thousand. -/
theorem polya_vinogradov_odd_le_thousand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hQ : q ≤ 1000) (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  by_cases h7 : 7 ≤ q
  · exact PVCases1122.odd_from_truncated χ PVLemmas1122.pomerance_sec4
      (odd_truncated_of_le_thousand χ hχ h7 hQ hodd) M N
  · exact PVCases1122.odd_small χ hχ hq (by omega) hodd M N

/-- At modulus two to the thirty second power, the full length truncation remainder
is negative. This is a route obstruction, not a refutation of Pomerance Theorem 1. -/
theorem full_length_remainder_negative :
    1 / (2 * π) * sqrt (4294967296 : ℝ) * log 4294967296 +
        1 / π * sqrt 4294967296 * log (log 4294967296) + sqrt 4294967296 -
      sqrt 4294967296 / π *
        (log 2147483647 + eulerMascheroniConstant + log 2 + 3 / 2147483647) < 0 := by
  have hq : log (4294967296 : ℝ) = 32 * log 2 := by
    convert Real.log_pow (2 : ℝ) 32 using 1; norm_num
  have hH : 30 * log 2 ≤ log (2147483647 : ℝ) := by
    calc
      30 * log 2 = log ((2 : ℝ) ^ 30) := (Real.log_pow _ _).symm
      _ ≤ log 2147483647 := Real.log_le_log (by positivity) (by norm_num)
  have hll : log (log (4294967296 : ℝ)) ≤ 4 := by
    have hp : 0 < log (4294967296 : ℝ) := by rw [hq]; positivity
    apply (Real.log_le_iff_le_exp hp).2
    have h1 : log (4294967296 : ℝ) ≤ 23 := by
      rw [hq]
      linarith [Real.log_two_lt_d9]
    have h2 : (23 : ℝ) ≤ exp 4 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
      norm_num [Finset.sum_range_succ] at h
      linarith
    exact h1.trans h2
  have hf : log (4294967296 : ℝ) / 2 + log (log 4294967296) + π -
      log 2147483647 - eulerMascheroniConstant - log 2 - 3 / 2147483647 < 0 := by
    rw [hq] at hll ⊢
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.pi_lt_four,
      Real.one_half_lt_eulerMascheroniConstant]
  convert mul_neg_of_pos_of_neg
    (div_pos (show 0 < sqrt (4294967296 : ℝ) by positivity) Real.pi_pos) hf using 1; field_simp [Real.pi_ne_zero]; ring

end LeanLab.HelfgottMajor.PVOddRange681
