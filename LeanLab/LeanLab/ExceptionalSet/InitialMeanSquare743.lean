import LeanLab.ExceptionalSet.MeanSquareBridge729

/-!
Bhowmik and Grimmelt page 13 display 3.8 uses a Ramanujan series.
The arc energy estimates use its even Euler product and a zero main term at odd indices.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)
open LeanLab.BhowmikGrimmelt2026 (E2 singular MeanSquare38 ZeroBound)

/-- The initial segment estimate of P0029 page 13 display 3.8 in the normalization
of the arc energy bounds. The bound holds for every positive cutoff. -/
theorem initial_mean_square_of_zero_free {Θ ε : ℝ} (hΘ : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ range (N + 1), (RΛ n - (if Even n then Sing n else 0) * (n : ℝ)) ^ 2) ≤
        C * (N : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  classical
  have hmean : MeanSquare38 := LeanLab.BhowmikGrimmelt2026.mean_square_of150
    (LeanLab.BhowmikGrimmelt2026.major_arc_uniform_of150
      LeanLab.BhowmikGrimmelt2026.davenport_integer_half_formula592)
    LeanLab.BhowmikGrimmelt2026.hardy_critical_line_zero150
    LeanLab.BhowmikGrimmelt2026.arc_tails_sup150
  have hz : ZeroBound Θ := by
    intro q _ χ s hs _ hs1
    by_contra! h
    exact hZF q χ s h (by rintro rfl; simp at hs1) hs
  obtain ⟨C, hC⟩ := hmean Θ hΘ hz ε hε
  refine ⟨max C 0, le_max_right _ _, fun N hN => ?_⟩
  have hset : range (N + 1) = insert 0 (Icc 1 N) := by ext n; simp; omega
  rw [hset, sum_insert (by simp)]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  have hzero : RΛ 0 = 0 := by simp [RΛ, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_zero]
  rw [hzero, zero_pow (by decide : 2 ≠ 0), zero_add]
  calc
    _ = ∑ n ∈ Icc 1 N, (E2 n) ^ 2 := by
      refine sum_congr rfl fun n hn => ?_
      by_cases he : Even n
      · have hr : RΛ n = r2 n := rfl
        simpa only [Supply385.error, ite_eq_left he, hr, mul_comm (Sing n) (n : ℝ)] using
          congrArg (fun x : ℝ => x ^ 2) (Supply729.error_eq_E2_even729 n (mem_Icc.mp hn).1 he)
      · have hr : RΛ n = LeanLab.BhowmikGrimmelt2026.r2 n :=
          (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b) n).symm
        simp [he, hr, E2, LeanLab.BhowmikGrimmelt2026.meanSquare38_odd_singular n
          (Nat.not_even_iff_odd.mp he)]
    _ ≤ _ := (hC N hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end LeanLab.ExceptionalSet.BG2026.Decomp522a
