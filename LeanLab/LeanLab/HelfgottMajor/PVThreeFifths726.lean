import Mathlib

/-!
P0014 page 37 display 4.22. Scalar reduction of the two explicit character sum
budgets of display 4.20 to twice the conductor to the power three fifths.
The last theorem retains the half modulus and explicit character sum bounds as hypotheses.
No finite GRH premise is removed by this arithmetic.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PVThreeFifths726
open Real

/-- P0014 pages 36 and 37 displays 4.20 and 4.22. The even scalar budget is at most
 twice q to the power three fifths for q at least three. -/
theorem even_budget_le (q : ℝ) (hq : 3 ≤ q) :
    2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) +
      3 / 2 * sqrt q ≤ 2 * q ^ (3 / 5 : ℝ) := by
  have hq0 : 0 < q := by linarith
  set u := log q with hu
  have hu1 : 1 ≤ u := by
    have h3 : (1 : ℝ) ≤ log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact h3.trans (Real.log_le_log (by norm_num) hq)
  have hpi2 : 9.869 ≤ π ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hc1 : 2 / π ^ 2 ≤ 0.203 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc2 : 4 / π ^ 2 ≤ 0.406 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hl4 : log (4 : ℝ) ≤ 1.387 := by
    have heq : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [heq]
    linarith [Real.log_two_lt_d9]
  have hlu : log u ≤ u / 4 + 0.387 := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < u / 4 by positivity)
    rw [Real.log_div (by linarith) (by norm_num)] at ht
    linarith
  have hexp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 0.1 * u by positivity)
  have key : 0.203 * u + 0.406 * log u + 3 / 2 ≤ 2 * exp (0.1 * u) := by
    nlinarith [sq_nonneg (u - 5.225)]
  have hA : 2 / π ^ 2 * u ≤ 0.203 * u :=
    mul_le_mul_of_nonneg_right hc1 (by linarith)
  have hB : 4 / π ^ 2 * log u ≤ 0.406 * log u :=
    mul_le_mul_of_nonneg_right hc2 (Real.log_nonneg hu1)
  have hscalar : 2 / π ^ 2 * u + 4 / π ^ 2 * log u + 3 / 2 ≤
      2 * exp (0.1 * u) := by linarith
  have hsplit : q ^ (3 / 5 : ℝ) = sqrt q * exp (0.1 * u) := by
    rw [Real.sqrt_eq_rpow, hu, show (0.1 : ℝ) * log q = log q * 0.1 by ring,
      ← Real.rpow_def_of_pos hq0, ← Real.rpow_add hq0]
    norm_num
  calc
    _ = sqrt q * (2 / π ^ 2 * u + 4 / π ^ 2 * log u + 3 / 2) := by ring
    _ ≤ sqrt q * (2 * exp (0.1 * u)) :=
      mul_le_mul_of_nonneg_left hscalar (Real.sqrt_nonneg q)
    _ = _ := by rw [hsplit]; ring

/-- P0014 pages 36 and 37 displays 4.20 and 4.22. The odd scalar budget is at most
 twice q to the power three fifths for q at least three. -/
theorem odd_budget_le (q : ℝ) (hq : 3 ≤ q) :
    1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q ≤
      2 * q ^ (3 / 5 : ℝ) := by
  refine le_trans ?_ (even_budget_le q hq)
  have hs := Real.sqrt_nonneg q
  have hu : 0 ≤ log q := Real.log_nonneg (by linarith)
  have hlu : 0 ≤ log (log q) := Real.log_nonneg (by
    have h3 : (1 : ℝ) ≤ log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact h3.trans (Real.log_le_log (by norm_num) hq))
  have hc1 : 1 / (2 * π) ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc2 : 1 / π ≤ 4 / π ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h1 := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hs hu)
  have h2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hs hlu)
  nlinarith

/-- P0014 page 37 display 4.22. The half modulus budget suffices for every
 positive real q at most thirty two. -/
theorem half_budget_le (q : ℝ) (hq0 : 0 < q) (hq : q ≤ 32) :
    q / 2 ≤ 2 * q ^ (3 / 5 : ℝ) := by
  have h5 : (q ^ ((5 : ℝ)⁻¹)) ^ (5 : ℕ) = q := by
    simpa using Real.rpow_inv_natCast_pow (x := q) (n := 5) hq0.le (by norm_num)
  have hr : q ^ ((5 : ℝ)⁻¹) ≤ 2 := by
    by_contra h
    have hlt : (2 : ℝ) ^ 5 < (q ^ ((5 : ℝ)⁻¹)) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ (lt_of_not_ge h) (by norm_num) (by norm_num)
    rw [h5] at hlt
    norm_num at hlt
    linarith
  have hr0 := Real.rpow_nonneg hq0.le ((5 : ℝ)⁻¹)
  have hr2 : (q ^ ((5 : ℝ)⁻¹)) ^ 2 ≤ 4 := by nlinarith
  have hpow : q ^ (2 / 5 : ℝ) = (q ^ ((5 : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hq0.le]
    norm_num
  have hsplit : q = q ^ (3 / 5 : ℝ) * (q ^ ((5 : ℝ)⁻¹)) ^ 2 := by
    rw [← hpow, ← Real.rpow_add hq0]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hr2 (Real.rpow_nonneg hq0.le (3 / 5 : ℝ))
  rw [← hsplit] at hmul
  linarith

/-- P0014 page 37 display 4.22. CONDITIONAL ON the half modulus bound and one
 explicit character sum budget of display 4.20. This is their scalar implication. -/
theorem three_fifths_of_budgets (q M : ℝ) (hq : 1 ≤ q) (hhalf : M ≤ q / 2)
    (hpv : M ≤ 2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) +
        3 / 2 * sqrt q ∨
      M ≤ 1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q) :
    M ≤ 2 * q ^ (3 / 5 : ℝ) := by
  by_cases hsmall : q ≤ 32
  · exact hhalf.trans (half_budget_le q (by linarith) hsmall)
  · have hlarge : 3 ≤ q := by linarith
    rcases hpv with heven | hodd
    · exact heven.trans (even_budget_le q hlarge)
    · exact hodd.trans (odd_budget_le q hlarge)

end LeanLab.HelfgottMajor.PVThreeFifths726
