/-
P0069 page 3 display 1.9 and page 52 display 5.21. The short shifts
in 1.9 are at most z0 once log x is at least 64.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P01_lower_exceptional

namespace LeanLab.BHP1997.SplitP01

open DecompC165b LowerShortC165

/-- The upper shift in display 1.9 lies below the cutoff in display 5.21.
The paper leaves the large-x threshold implicit. -/
theorem short_shift_below_perron_cutoff {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 0 < x) (hlog : 64 ≤ Real.log x) {q : ℕ} (hqQ : q ≤ sieveQ ε x) :
    6 * (q : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) ≤
      Real.exp (-2 * Real.log x ^ (1 / 3 : ℝ)) := by
  let L := Real.log x
  have hL : 64 ≤ L := hlog
  have hL0 : 0 ≤ L := by linarith
  have hx1 : 1 ≤ x := Real.log_nonneg_iff hx |>.mp hL0
  have hroot : L ^ (1 / 3 : ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt : 8 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hL0).2 (by norm_num; exact hL)
  have hroot_scale : 2 * L ^ (1 / 3 : ℝ) ≤ L / 4 := by
    have h := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg L)
    rw [← pow_two, Real.sq_sqrt hL0] at h
    linarith
  have h6 : (6 : ℝ) ≤ Real.exp (L / 10) :=
    (by linarith [Real.add_one_le_exp (6 : ℝ)] : (6 : ℝ) ≤ Real.exp 6).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hQ : (sieveQ ε x : ℝ) ≤ Real.exp (L * (11 / 200)) := by
    rw [← Real.rpow_def_of_pos hx]
    exact (sieveQ_lt_rpow hε hε8 hx1).le
  have hq : (q : ℝ) ≤ Real.exp (L * (11 / 200)) :=
    (Nat.cast_le.mpr hqQ).trans hQ
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  change 6 * (q : ℝ) * sieveQ ε x ≤ Real.exp (-2 * L ^ (1 / 3 : ℝ)) *
    x ^ (11 / 20 + ε)
  calc
    _ ≤ Real.exp (L / 10) * Real.exp (L * (11 / 200)) * Real.exp (L * (11 / 200)) :=
      mul_le_mul (mul_le_mul h6 hq (by positivity) (by positivity)) hQ
        (by positivity) (by positivity)
    _ = Real.exp (21 / 100 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-2 * L ^ (1 / 3 : ℝ) + L * (11 / 20 + ε)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hL0 hε.le]
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hx]

end LeanLab.BHP1997.SplitP01
