import LeanLab.HelfgottMajor.Band679

/-!
Scalar audit of the low band simplicity route.
Source: Helfgott book chapter 16 page 431 display 16.21 and the use of display 3.95.
These results concern the numerical error budget, not actual zeros.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623

/-- The count main term vanishes at the top of the conductor band. -/
theorem bookMain_band_top_eq_zero (q : ℕ) [NeZero q] :
    bookMain q (2 * Real.pi * Real.exp 1 / (q : ℝ)) = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp [bookMain, mul_div_cancel₀ _ hq]

/-- A scalar count equal to two satisfies the stated error budget at the band top.
This is not an assertion about the count of any actual L function. -/
theorem bookError_band_top_allows_two (q : ℕ) [NeZero q] :
    |(2 : ℝ) - bookMain q (2 * Real.pi * Real.exp 1 / (q : ℝ))| ≤
      bookError q (2 * Real.pi * Real.exp 1 / (q : ℝ)) := by
  have h := book_band_top_envelope_gt_three_task679 q
  rw [bookMain_band_top_eq_zero, zero_add] at h
  rw [bookMain_band_top_eq_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The single scalar error inequality at the band top does not force a natural
count to be at most one. This does not refute simplicity of actual zeros. -/
theorem bookError_band_top_not_simple_criterion (q : ℕ) [NeZero q] :
    ¬ ∀ m : ℕ,
      |(m : ℝ) - bookMain q (2 * Real.pi * Real.exp 1 / (q : ℝ))| ≤
        bookError q (2 * Real.pi * Real.exp 1 / (q : ℝ)) → m ≤ 1 := by
  intro h
  have := h 2 (bookError_band_top_allows_two q)
  omega

#print axioms bookError_band_top_not_simple_criterion
#print axioms bookMain_band_top_eq_zero
#print axioms bookError_band_top_allows_two

end LeanLab.HelfgottMajor.ZeroCount1623
