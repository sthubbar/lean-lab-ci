import LeanLab.HelfgottMajor.Residue123

/-!
P0014 page 36, the trivial partial sum bound and display 4.21.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PVFourFifths719
open Real Finset

/-- P0014 page 36 before display 4.20: a nonprincipal character has M at most q over two. -/
theorem partial_sum_le_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (n : ℕ) :
    ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤ (q : ℝ) / 2 := by
  rw [Residue123.sum_Icc_eq_psum]
  exact Residue123.norm_psum_le_half χ hne n

/-- Derived real variable comparison for P0014 page 36, displays 4.20 and 4.21. -/
theorem even_coeff_le_rpow (x : ℝ) (hx : 32 ≤ x) :
    2 / π ^ 2 * log x + 4 / π ^ 2 * log (log x) + 3 / 2 ≤ x ^ (3 / 10 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h32 : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]
    norm_num
  have h8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have hl32 : 3 ≤ log (32 : ℝ) ∧ log (32 : ℝ) ≤ 7 / 2 := by
    rw [h32]
    constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
  have hl : log (32 : ℝ) ≤ log x := log_le_log (by norm_num) hx
  have hl0 : 0 < log x := by linarith
  have h4 : log (4 : ℝ) ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have ht : log (log x) ≤ log x / 4 + 2 / 5 := by
    have h := log_le_sub_one_of_pos (show 0 < log x / 4 by positivity)
    rw [log_div hl0.ne' (by norm_num)] at h
    linarith
  have hpi : (49 : ℝ) / 5 ≤ π ^ 2 := by nlinarith [pi_gt_d2, pi_pos]
  have ha : (3 : ℝ) / π ^ 2 ≤ 15 / 49 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb : (8 : ℝ) / (5 * π ^ 2) ≤ 8 / 49 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpoly : 2 / π ^ 2 * log x + 4 / π ^ 2 * log (log x) + 3 / 2 ≤
      (15 / 49 : ℝ) * log x + 163 / 98 := by
    calc
      _ ≤ 2 / π ^ 2 * log x + 4 / π ^ 2 * (log x / 4 + 2 / 5) + 3 / 2 := by
        gcongr
      _ = 3 / π ^ 2 * log x + (8 / (5 * π ^ 2) + 3 / 2) := by
        field_simp
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ha hl0.le]
  have hs : ((32 : ℝ) ^ (3 / 10 : ℝ)) ^ 2 = 8 := by
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 32)]
    rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 32)]
    have he : log (32 : ℝ) * ((3 / 10 : ℝ) * ((2 : ℕ) : ℝ)) = log 8 := by
      rw [h32, h8]
      push_cast
      ring
    rw [he, exp_log (by norm_num)]
  have hs0 : 0 ≤ (32 : ℝ) ^ (3 / 10 : ℝ) := by positivity
  have hslo : (14 : ℝ) / 5 ≤ (32 : ℝ) ^ (3 / 10 : ℝ) := by nlinarith
  have hd := add_one_le_exp ((3 / 10 : ℝ) * (log x - log 32))
  have hprod := mul_le_mul hslo hd (by nlinarith :
    0 ≤ (3 / 10 : ℝ) * (log x - log 32) + 1) hs0
  have he : (32 : ℝ) ^ (3 / 10 : ℝ) * exp ((3 / 10 : ℝ) * (log x - log 32)) =
      x ^ (3 / 10 : ℝ) := by
    rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 32), rpow_def_of_pos hx0, ← exp_add]
    congr 1
    ring
  rw [he] at hprod
  have htan : (14 / 5 : ℝ) + 21 / 25 * (log x - log 32) ≤ x ^ (3 / 10 : ℝ) := by
    convert hprod using 1 <;> ring
  exact hpoly.trans (by linarith)

/-- P0014 page 36 display 4.21, from the trivial and explicit Pomerance bounds. -/
theorem polya_vinogradov_four_fifths {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    (⨆ n : ℕ, ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖) ≤ (q : ℝ) ^ (4 / 5 : ℝ) := by
  exact Residue123.charSumMax_le χ hχ hq

example : type_of% @polya_vinogradov_four_fifths =
    type_of% @Residue123.charSumMax_le := rfl

end LeanLab.HelfgottMajor.PVFourFifths719
