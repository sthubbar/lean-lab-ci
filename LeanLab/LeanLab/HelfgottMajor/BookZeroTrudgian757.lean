import LeanLab.HelfgottMajor.BookZeroLevelOne757

/-!
The two argument bounds of Helfgott Part I page 73 display 3.63 follow from
Ismail, Explicit bounds for S of T at finite heights, page 2, Theorem 1.1 and Table 1.
https://doi.org/10.5281/zenodo.23301655
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open ZeroCount1623 BookZeroS1127 Backlund746

/-- The first count estimate from displays 3.62 and 3.63.
CONDITIONAL ON Ismail Theorem 1.1 for Table 1 row 2. -/
theorem zeta_362_363_first_of_ismail
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817) :
    type_of% @BookZeroSplit1122.zeta_362_363_first := by
  intro χ T hT
  have hT1 : 1 < T := by linarith
  have hlog := Real.log_pos hT1
  have hB := continuousAt_loglog hT1 0.134791 0.159606 1.505817
  have hc := book_count_bound_of_argument χ le_rfl (show 14 < T by linarith)
    (lt_add_one T) _ hB (fun t ht _ hord => hS t (by linarith [Real.exp_one_lt_d9]) hord)
  have h5 : Real.log 5 ≤ 3.5 :=
    (Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ) ≤ 31)).trans
      BookZeroHonest1123.log_31_le
  have htan := Real.log_le_sub_one_of_pos (div_pos hlog (by norm_num : (0 : ℝ) < 5))
  rw [Real.log_div hlog.ne' (by norm_num)] at htan
  linarith

/-- The second count estimate from displays 3.62 and 3.63.
CONDITIONAL ON Ismail Theorem 1.1 for Table 1 rows 2 and 9. -/
theorem zeta_362_363_second_of_ismail
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ min
        (0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817)
        (0.105234 * Real.log t + 0.214408 * Real.log (Real.log t) + 3.175432)) :
    type_of% @BookZeroSplit1122.zeta_362_363_second := by
  intro χ T hT
  have hB := continuousAt_loglog (show 1 < T by linarith) 0.112 0.278 2.51
  have hc := book_count_bound_of_argument χ le_rfl (show 14 < T by linarith) (lt_add_one T) _ hB
    (fun t ht _ hord => by
      have hte : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
      have hlog : 1 ≤ Real.log t :=
        (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hte)).mpr hte
      have hbound := hS t hte hord
      set x := Real.log t
      have hx0 : 0 < x := by linarith
      have hl0 : 0 ≤ Real.log x := Real.log_nonneg hlog
      rcases le_or_gt x 62 with h62 | h62
      · refine (hbound.trans (min_le_left _ _)).trans ?_
        rcases le_or_gt x 44 with h44 | h44
        · linarith
        · have hexp : Real.exp 3.5 ≤ 44 := by
            have he7 : Real.exp 7 ≤ (2.72 : ℝ) ^ 7 :=
              calc
                _ = Real.exp 1 ^ (7 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
                _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
            have he : Real.exp 3.5 ^ 2 = Real.exp 7 := by
              rw [← Real.exp_nat_mul]
              norm_num
            nlinarith [Real.exp_pos 3.5, sq_nonneg (Real.exp 3.5 - 44)]
          have hl : 3.5 ≤ Real.log x :=
            (Real.le_log_iff_exp_le hx0).2 (hexp.trans h44.le)
          linarith
      · refine (hbound.trans (min_le_right _ _)).trans ?_
        have hexp : Real.exp 4 ≤ 62 :=
          calc
            _ = Real.exp 1 ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (2.72 : ℝ) ^ 4 :=
              pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
            _ ≤ _ := by norm_num
        have hl : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 (hexp.trans h62.le)
        linarith)
  linarith

end LeanLab.HelfgottMajor.BookZeroWindow757
