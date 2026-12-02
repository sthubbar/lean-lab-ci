import LeanLab.HelfgottMajor.BookZeroHonest1123

/-!
The height domain of the zeta window associated with Helfgott Part I page 73 display 3.62.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open ZeroCount1623

/-- The sealed log height conditions admit the negative height `-Real.exp 31`.
At that height the zero count vanishes and the proposed error bound fails. -/
theorem zeta_window_counterexample :
    ∃ T : ℝ, 25.5 ≤ Real.log T ∧ Real.log T ≤ 31 ∧
      6.3 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 <
        |bookCount (1 : DirichletCharacter ℂ 1) T - bookMain 1 T - 7 / 8| := by
  let T := -Real.exp 31
  have hT : T < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hlog : Real.log T = 31 := by
    rw [show T = -Real.exp 31 from rfl, Real.log_neg_eq_log, Real.log_exp]
  refine ⟨T, by rw [hlog]; norm_num, hlog.le, ?_⟩
  have hempty : (stripZeros_finite (1 : DirichletCharacter ℂ 1) T).toFinset = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ => ?_
    have hheight := ((stripZeros_finite (1 : DirichletCharacter ℂ 1) T).mem_toFinset.mp hρ).2.2.2
    exact (not_le_of_gt hT) ((abs_nonneg ρ.im).trans hheight)
  have hcount : bookCount (1 : DirichletCharacter ℂ 1) T = 0 := by simp [bookCount, hempty]
  have hscale : T / (2 * Real.pi) ≤ -1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [T]
    linarith [Real.add_one_le_exp (31 : ℝ), Real.pi_lt_four]
  have hlogarg : 23 ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) := by
    rw [Real.log_div hT.ne (by positivity), hlog,
      Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity), Real.pi_lt_four]
  have hmain : bookMain 1 T ≤ -23 := by
    unfold bookMain
    rw [Nat.cast_one, one_mul]
    calc
      _ ≤ (-1) * Real.log (T / (2 * Real.pi * Real.exp 1)) :=
        mul_le_mul_of_nonneg_right hscale (by linarith)
      _ ≤ -23 := by linarith
  have hlinear : 5 / (48 * Real.pi * T) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hT.le)
  have hcubic : 0.068 / T ^ 3 ≤ 0 := by
    apply div_nonpos_of_nonneg_of_nonpos (by norm_num)
    rw [pow_succ T 2]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) hT.le
  rw [hcount]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The witness refutes the exact type of the sealed declaration. -/
theorem zeta_window_type_false : ¬ (type_of% @BookZeroHonest1123.zeta_window) := by
  intro hwindow
  obtain ⟨T, hlo, hhi, hfail⟩ := zeta_window_counterexample
  exact (not_le_of_gt hfail) (hwindow 1 hlo hhi)

end LeanLab.HelfgottMajor.BookZeroWindow757
