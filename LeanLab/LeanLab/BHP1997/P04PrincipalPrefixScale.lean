/-
P0069 page 52 displays 5.19 and 5.20. The reference window has length y over the square
of the Perron cutoff. AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.DecompC165d

/-- An error budget expressed only as a fixed negative power of the logarithm eventually
exceeds any fixed constant times the reference window proportion and a logarithmic saving. -/
theorem p04_principal_522_prefix_scale_too_large (A B C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop,
      C * (1 / Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2) * Real.log x ^ (-A) <
        Real.log x ^ (-B) := by
  have hU := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp
    Real.tendsto_log_atTop
  have hDominates := ((isLittleO_rpow_exp_atTop (3 * (B - A))).const_mul_left C).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hU.eventually hDominates, Filter.eventually_gt_atTop (1 : ℝ)] with x hL hx
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let L := Real.log x
  have hLpos : 0 < L := Real.log_pos hx
  have hUpos : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hT1 : 1 < T := Real.one_lt_exp_iff.mpr hUpos
  have hT0 : 0 < T := by linarith
  change ‖C * (L ^ (1 / 3 : ℝ)) ^ (3 * (B - A))‖ ≤ 1 * ‖T‖ at hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hUpos.le _)),
    abs_of_pos hT0, one_mul, ← Real.rpow_mul hLpos.le] at hL
  have hExponent : (1 / 3 : ℝ) * (3 * (B - A)) = B - A := by ring
  rw [hExponent] at hL
  have hmain : C * L ^ (B - A) / T ^ 2 < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [one_mul, sq]
    have hTT : T < T * T := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hT1 hT0
    exact hL.trans_lt hTT
  have hlog : L ^ (-A) = L ^ (B - A) * L ^ (-B) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  change C * (1 / T ^ 2) * L ^ (-A) < L ^ (-B)
  rw [hlog]
  calc
    _ = (C * L ^ (B - A) / T ^ 2) * L ^ (-B) := by ring
    _ < 1 * L ^ (-B) := mul_lt_mul_of_pos_right hmain (Real.rpow_pos_of_pos hLpos _)
    _ = _ := one_mul _

end LeanLab.BHP1997.DecompC165d
