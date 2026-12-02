import LeanLab.HelfgottMajor.Book362Trudgian746
import LeanLab.HelfgottMajor.BookZeroFirst757

/-!
The sentence for the trivial character after Helfgott Part I page 86 display 3.95.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open ZeroCount1623 BookZeroS1127 Backlund746

/-- The modulus one instance of display 3.95.
CONDITIONAL ON Ismail Theorem 1.1 for Table 1 row 2. -/
theorem zeta_book_395_of_ismail (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 1 ≤ T)
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817) :
    |bookCount χ T - bookMain 1 T| ≤ bookError 1 T := by
  unfold bookError
  rw [Nat.cast_one, one_mul]
  have hx := Real.log_nonneg hT
  rcases le_or_gt T 14.13 with hlow | hhigh
  · have hcount := book_count_eq_zero_before_first χ (T := T) (by linarith)
    have hceiling : T ≤ 2 * Real.pi * Real.exp 1 := by
      have hp : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have he : 2.7 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      linarith [mul_le_mul hp he (by norm_num) (by positivity)]
    have hmain := BookZeroSplit1122.bookMain_one_band hT hceiling
    rw [hcount, abs_le]
    constructor <;> linarith [hmain.1, hmain.2]
  · have hT0 : 0 < T := by linarith
    have hlog := Real.log_pos (show 1 < T by linarith)
    have hB := continuousAt_loglog (show 1 < T by linarith) 0.134791 0.159606 1.505817
    have hc := book_count_bound_of_argument χ le_rfl (show 14 < T by linarith)
      (lt_add_one T) _ hB (fun t ht _ hord => hS t (by linarith [Real.exp_one_lt_d9]) hord)
    have h12 : Real.log 12 ≤ 3.5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (12 : ℝ) ≤ 31)).trans
        BookZeroHonest1123.log_31_le
    have htan := Real.log_le_sub_one_of_pos (div_pos hlog (by norm_num : (0 : ℝ) < 12))
    rw [Real.log_div hlog.ne' (by norm_num)] at htan
    have h1 : 5 / (48 * Real.pi * T) ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]
      have hprod : 42 ≤ Real.pi * T := by
        calc
          _ ≤ 3 * T := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hT0.le
      linarith
    have h2 : 0.068 / T ^ 3 ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (by norm_num) (show (14 : ℝ) ≤ T by linarith) 3]
    have habs := abs_add_le (bookCount χ T - bookMain 1 T - 7 / 8) (7 / 8 : ℝ)
    rw [sub_add_cancel, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8)] at habs
    linarith

end LeanLab.HelfgottMajor.BookZeroWindow757
