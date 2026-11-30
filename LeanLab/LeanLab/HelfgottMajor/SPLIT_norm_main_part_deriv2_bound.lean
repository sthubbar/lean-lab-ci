import Mathlib
import LeanLab.HelfgottMajor.SPLIT_norm_main_part_sub_le

/-!
# Proof of the LEAF `deriv2_main_part_le` of `HelfgottMajor/SPLIT_norm_main_part_sub_le`

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.B1129S3_d2

open Real Complex

/-- `log 10 < 5/2`, from `log 10 = 3 log 2 + log (5/4)`, `log 2 < 0.6931471808` and
`log x ≤ x - 1`.  Proved. -/
theorem log_ten_lt : Real.log 10 < 5 / 2 := by
  have h : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  push_cast
  linarith

/-- One term of `M''`: for `1 ≤ n ≤ 10`, `1 ≤ Re z` and `‖z - 1‖ ≤ 2`,
`‖((z - 1) log² n - 2 log n) / n^z‖ ≤ 7 log n / n`.  Proved. -/
theorem norm_deriv2_term_le (n : ℕ) (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (z : ℂ) (h1 : 1 ≤ z.re)
    (hz1 : ‖z - 1‖ ≤ 2) :
    ‖((z - 1) * Complex.log n ^ 2 - 2 * Complex.log n) / (n : ℂ) ^ z‖ ≤
      7 * Real.log n / n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn10R : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hL1 : Real.log n ≤ 5 / 2 :=
    (Real.log_le_log (by linarith) hn10R).trans log_ten_lt.le
  rw [← Complex.natCast_log, norm_div, norm_natCast_cpow_of_pos (by omega)]
  have hden : (n : ℝ) ≤ (n : ℝ) ^ z.re := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ z.re := Real.rpow_le_rpow_of_exponent_le hnR h1
  have hnum : ‖(z - 1) * (Real.log n : ℂ) ^ 2 - 2 * (Real.log n : ℂ)‖ ≤ 7 * Real.log n := by
    calc ‖(z - 1) * (Real.log n : ℂ) ^ 2 - 2 * (Real.log n : ℂ)‖
        ≤ ‖(z - 1) * (Real.log n : ℂ) ^ 2‖ + ‖2 * (Real.log n : ℂ)‖ := norm_sub_le _ _
      _ = ‖z - 1‖ * Real.log n ^ 2 + 2 * Real.log n := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hL0]
          norm_num
      _ ≤ 2 * Real.log n ^ 2 + 2 * Real.log n := by
          have := mul_le_mul_of_nonneg_right hz1 (sq_nonneg (Real.log n))
          linarith
      _ ≤ 7 * Real.log n := by nlinarith
  have hnpos : (0 : ℝ) < n := by linarith
  calc ‖(z - 1) * (Real.log n : ℂ) ^ 2 - 2 * (Real.log n : ℂ)‖ / (n : ℝ) ^ z.re
      ≤ 7 * Real.log n / (n : ℝ) ^ z.re := by
        apply div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 7 * Real.log n / n := by
        apply div_le_div_of_nonneg_left (by linarith) hnpos hden

/-- `∑_{n ≤ 10} 7 log n / n ≤ 34`, using `log 1 = 0` and `log n ≤ log 10 < 5/2`; the true value
is `18.85`, the crude bound `33.76`.  Proved. -/
theorem sum_seven_log_div_le : ∑ n ∈ Finset.Icc (1 : ℕ) 10, 7 * Real.log n / n ≤ 34 := by
  have hb : ∀ k : ℕ, 2 ≤ k → k ≤ 10 → Real.log k ≤ 5 / 2 := fun k hk2 hk10 =>
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk10)).trans
      log_ten_lt.le
  have e : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [e]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  push_cast
  rw [Real.log_one]
  have b2 := hb 2 (by norm_num) (by norm_num)
  have b3 := hb 3 (by norm_num) (by norm_num)
  have b4 := hb 4 (by norm_num) (by norm_num)
  have b5 := hb 5 (by norm_num) (by norm_num)
  have b6 := hb 6 (by norm_num) (by norm_num)
  have b7 := hb 7 (by norm_num) (by norm_num)
  have b8 := hb 8 (by norm_num) (by norm_num)
  have b9 := hb 9 (by norm_num) (by norm_num)
  have b10 := hb 10 (by norm_num) (by norm_num)
  push_cast at b2 b3 b4 b5 b6 b7 b8 b9 b10
  linarith

/-- The parent LEAF `B1129S3_sub.deriv2_main_part_le`, verbatim: `‖M''‖ ≤ 44` on the piece,
by the triangle inequality, `norm_deriv2_term_le`, `sum_seven_log_div_le` and
`‖10^{1-z}‖ = 10^{1 - Re z} ≤ 1`, total at most `34 + 25/4`.  Proved. -/
theorem deriv2_main_part_le_of_leaves (z : ℂ) (h1 : 1 ≤ z.re) (h2 : z.re ≤ 6 / 5)
    (hz : z.im = 3 / 2) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, ((z - 1) * Complex.log n ^ 2 - 2 * Complex.log n) /
        (n : ℂ) ^ z) + (10 : ℂ) ^ (1 - z) * Complex.log 10 ^ 2‖ ≤ 44 := by
  have hz1 : ‖z - 1‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hz]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)]
    linarith
  have hsum : ‖∑ n ∈ Finset.Icc (1 : ℕ) 10, ((z - 1) * Complex.log n ^ 2 -
      2 * Complex.log n) / (n : ℂ) ^ z‖ ≤ 34 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans
      sum_seven_log_div_le)
    obtain ⟨hn1, hn10⟩ := Finset.mem_Icc.mp hn
    exact norm_deriv2_term_le n hn1 hn10 z h1 hz1
  have h10 : ‖(10 : ℂ) ^ (1 - z) * Complex.log 10 ^ 2‖ ≤ 25 / 4 := by
    have e10 : (10 : ℂ) = ((10 : ℝ) : ℂ) := by norm_num
    have hl : Complex.log 10 = ((Real.log 10 : ℝ) : ℂ) := by
      rw [e10, Complex.ofReal_log (by norm_num)]
    rw [norm_mul, norm_pow, hl, Complex.norm_real, Real.norm_eq_abs, e10,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hp : (10 : ℝ) ^ (1 - z).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
    have hl0 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have hsq : |Real.log 10| ^ 2 ≤ 25 / 4 := by
      rw [abs_of_nonneg hl0]; nlinarith [log_ten_lt]
    have hp0 : 0 ≤ (10 : ℝ) ^ (1 - z).re := Real.rpow_nonneg (by norm_num) _
    nlinarith [sq_nonneg |Real.log 10|]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 34 + 25 / 4 := add_le_add hsum h10
    _ ≤ 44 := by norm_num

example : type_of% @deriv2_main_part_le_of_leaves =
    type_of% @LeanLab.HelfgottMajor.B1129S3_sub.deriv2_main_part_le := rfl

/-- A positive natural number to a complex power is the complex exponential of the exponent
times its real logarithm.  This converts the finite grid evaluations into exponential
bounds.  Proved. -/
theorem natCast_cpow_exp_pos (n : ℕ) (hn : 0 < n) (z : ℂ) :
    (n : ℂ) ^ z = Complex.exp (z * Complex.log n) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)), ← Complex.natCast_log,
    mul_comm]

/-- LEAF: S3-18-p2 grid point `k = 0` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 1 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.74035`.  MEDIUM. -/
theorem deriv_main_part_grid_le_0 (z : ℂ) (hz : z = ((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  sorry

/-- LEAF: S3-18-p2 grid point `k = 1` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 21 / 20 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73751`.  MEDIUM. -/
theorem deriv_main_part_grid_le_1 (z : ℂ) (hz : z = ((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  sorry

/-- LEAF: S3-18-p2 grid point `k = 2` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 11 / 10 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73589`.  MEDIUM. -/
theorem deriv_main_part_grid_le_2 (z : ℂ) (hz : z = ((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  sorry

/-- LEAF: S3-18-p2 grid point `k = 3` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 23 / 20 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73524`.  MEDIUM. -/
theorem deriv_main_part_grid_le_3 (z : ℂ) (hz : z = ((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  sorry

/-- LEAF: S3-18-p2 grid point `k = 4` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 6 / 5 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73538`.  MEDIUM. -/
theorem deriv_main_part_grid_le_4 (z : ℂ) (hz : z = ((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  sorry

/-- The parent LEAF `B1129S3_sub.deriv_main_part_grid_le`, verbatim, from the five per grid
point leaves by cases on `k ≤ 4`.  Proved from leaves. -/
theorem deriv_main_part_grid_le_of_leaves (k : ℕ) (hk : k ≤ 4) (z : ℂ)
    (hz : z = ((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  interval_cases k
  · exact deriv_main_part_grid_le_0 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_1 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_2 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_3 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_4 z (by rw [hz]; norm_num)

example : type_of% @deriv_main_part_grid_le_of_leaves =
    type_of% @LeanLab.HelfgottMajor.B1129S3_sub.deriv_main_part_grid_le := rfl

end LeanLab.HelfgottMajor.B1129S3_d2
