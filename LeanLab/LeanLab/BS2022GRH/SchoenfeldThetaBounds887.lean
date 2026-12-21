/- AI wrote this Lean code. Rosser and Schoenfeld 1962, p. 72, displays
   4.5 and 4.6. Binary Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldRW599bS76
import LeanLab.BS2022GRH.ThetaInputs224
import LeanLab.LiuWang2002.P2M655Core

namespace LeanLab.BS2022GRH.SchoenfeldThetaBounds887

open Real SchoenfeldRW599bS76
open LeanLab.LiuWang2002.P2M655.DusartCert

set_option maxRecDepth 20000 in
private theorem theta_at_1409_lower : (1345.5622 : ℝ) ≤ Chebyshev.theta 1409 := by
  have h := (log_bounds (10 ^ 14) (P 1409) 1 1941 (by decide +kernel)).1
  have hnum : 134556220000000000 ≤ logLo (10 ^ 14) (P 1409) 1 1941 := by decide +kernel
  have hnumR : (134556220000000000 : ℝ) ≤ (logLo (10 ^ 14) (P 1409) 1 1941 : ℝ) := by
    exact_mod_cast hnum
  norm_num only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_one] at h hnumR
  exact (show (1345.5622 : ℝ) ≤ log (P 1409) by linarith).trans (log_P_le_theta 1409)

/-- The small interval between the two published cutoffs in displays 4.5 and 4.6. -/
theorem theta_gap_lower (x : ℝ) (hx : 1420.9 ≤ x) (hx' : x ≤ 1423) :
    x - 2.05282 * √x < Chebyshev.theta x := by
  have hs : (37.72267 : ℝ) ≤ √(1423 : ℝ) :=
    (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hsx : (2 : ℝ) ≤ √x := by
    apply (le_sqrt (by norm_num) (by linarith : 0 ≤ x)).mpr
    linarith
  have hxs := sqrt_le_sqrt hx'
  have hmono : x - 2.05282 * √x ≤ 1423 - 2.05282 * √(1423 : ℝ) := by
    nlinarith [sq_sqrt (by linarith : 0 ≤ x), sq_sqrt (by norm_num : (0 : ℝ) ≤ 1423),
      mul_nonneg (sub_nonneg.mpr hxs)
        (by linarith : 0 ≤ √(1423 : ℝ) + √x - 2.05282)]
  have hh := (theta_at_1409_lower.trans (Chebyshev.theta_mono (by linarith : (1409 : ℝ) ≤ x)))
  linarith

/-- Rosser and Schoenfeld Theorem 19 from the checked small range and Buthe 2018 display 1.6. -/
theorem thm19_of_buthe
    (hB : ∀ x : ℝ, 1423 ≤ x → x ≤ 1e19 → x - Chebyshev.theta x ≤ 1.95 * √x) :
    ∀ x : ℝ, (0 < x ∧ x ≤ 1420.9) ∨ (1423 ≤ x ∧ x ≤ 10 ^ 8) →
      x - 2 * √x < Chebyshev.theta x := by
  intro x hx
  rcases hx with ⟨hx, hsmall⟩ | ⟨hlarge, hx8⟩
  · exact rs62_thm19_small_S76 x hx hsmall
  · linarith [hB x hlarge (by linarith), sqrt_pos.mpr (by linarith : 0 < x)]

/-- Rosser and Schoenfeld Theorem 18 from the checked finite range and Buthe 2018 Theorem 2. -/
theorem thm18_of_buthe
    (hB : ∀ x : ℝ, 1423 ≤ x → x ≤ 1e19 → x - Chebyshev.theta x ≤ 1.95 * √x)
    (hB' : ∀ x : ℝ, 1 ≤ x → x ≤ 1e19 → (0.05 : ℝ) * √x < x - Chebyshev.theta x) :
    ∀ x : ℝ, 0 < x → x ≤ 10 ^ 8 → x - 2.05282 * √x < Chebyshev.theta x ∧ Chebyshev.theta x < x := by
  intro x hx hx8
  have hs := sqrt_pos.mpr hx
  constructor
  · rcases le_or_gt x 1420.9 with hsmall | hrest
    · linarith [rs62_thm19_small_S76 x hx hsmall]
    rcases le_or_gt x 1423 with hgap | hlarge
    · exact theta_gap_lower x hrest.le hgap
    · linarith [hB x hlarge.le (by linarith)]
  · rcases le_or_gt 1 x with h1 | hsmall
    · linarith [hB' x h1 (by linarith)]
    · rwa [Chebyshev.theta_eq_zero_of_le_one hsmall.le]

#print axioms theta_gap_lower
#print axioms thm19_of_buthe
#print axioms thm18_of_buthe

end LeanLab.BS2022GRH.SchoenfeldThetaBounds887
