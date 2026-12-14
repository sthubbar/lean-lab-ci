import LeanLab.HelfgottMajor.ZeroCount1623

/-!
A negative height in the logarithmic window of the sealed zeta bound.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroHonest1123

open LeanLab.HelfgottMajor.ZeroCount1623

/-- The formal window in the leaf for book page 73 admits minus exp 26. -/
theorem zeta_window_counterexample :
    ∃ T : ℝ, 25.5 ≤ Real.log T ∧ Real.log T ≤ 31 ∧
      ¬ |bookCount (1 : DirichletCharacter ℂ 1) T - bookMain 1 T - 7 / 8| ≤
        6.3 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  let x := Real.exp 26
  have hx : 100 < x := by
    dsimp [x]
    linarith [Real.quadratic_le_exp_of_nonneg (x := 26) (by norm_num)]
  have hlog : Real.log (-x) = 26 := by rw [Real.log_neg_eq_log, Real.log_exp]
  refine ⟨-x, by rw [hlog]; norm_num, by rw [hlog]; norm_num, ?_⟩
  have hc : bookCount (1 : DirichletCharacter ℂ 1) (-x) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
    have ht : |z.im| ≤ -x := hz.1.2.2.2
    linarith [abs_nonneg z.im]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hπ := Real.pi_lt_four
  have hπ₀ := Real.pi_pos
  have hden : 2 * Real.pi * Real.exp 1 < 24 :=
    mul_lt_mul_of_pos_right (by linarith : 2 * Real.pi < 8) (Real.exp_pos 1) |>.trans
      (by linarith : 8 * Real.exp 1 < 24)
  have harg : Real.exp 1 ≤ x / (2 * Real.pi * Real.exp 1) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hden.le (Real.exp_pos 1).le]
  have hl : 1 ≤ Real.log (x / (2 * Real.pi * Real.exp 1)) := by
    simpa using Real.log_le_log (Real.exp_pos 1) harg
  have hscale : 10 ≤ x / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hmain : bookMain 1 (-x) ≤ -10 := by
    simp only [bookMain, Nat.cast_one, one_mul, neg_div, Real.log_neg_eq_log, neg_mul, neg_le_neg_iff]
    simpa using mul_le_mul hscale hl (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have hn : -x < 0 := by linarith
  have h1 : 5 / (48 * Real.pi * -x) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)
  have h2 : (0.068 : ℝ) / (-x) ^ 3 ≤ 0 := by
    apply div_nonpos_of_nonneg_of_nonpos (by norm_num)
    rw [show (-x) ^ 3 = -(x ^ 3) by ring]
    linarith [show 0 ≤ x ^ 3 by positivity]
  intro h
  rw [hc] at h
  linarith [(abs_le.mp h).2]

end LeanLab.HelfgottMajor.BookZeroHonest1123
