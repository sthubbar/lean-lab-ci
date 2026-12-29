import LeanLab.HelfgottMajor.Decomp503a

/-!
P0014 page 10, Theorem 3.1. At negative ordinates, nonpositive shifts
give a rate stronger than the exponential branch of display 4.34.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PairingFast937

open Real SplitGaussian123

/-- The equal sign contour coefficient is absorbed uniformly at heights at least one hundred. -/
theorem fast_contour_scalar {t : ℝ} (ht : 100 ≤ t) :
    9 * t * sqrt t * exp (-(π / 4) * t) ≤ exp (-0.4598 * t) := by
  have ht0 : 0 < t := by linarith
  have hs : (9 : ℝ) ≤ sqrt t := le_sqrt_of_sq_le (by linarith)
  have hs' : 9 * sqrt t ≤ t := by
    have h := mul_le_mul_of_nonneg_right hs (sqrt_nonneg t)
    rwa [← pow_two, sq_sqrt ht0.le] at h
  have hpoly : 9 * t * sqrt t ≤ t ^ 2 := by
    calc
      _ = t * (9 * sqrt t) := by ring
      _ ≤ t * t := mul_le_mul_of_nonneg_left hs' ht0.le
      _ = _ := by ring
  have he : t ^ 2 ≤ exp (0.3 * t) := by
    have h := pow_div_factorial_le_exp (x := 0.3 * t) (by positivity) 4
    norm_num at h
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) ht 2
    have hfour := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
    nlinarith only [h, hfour, sq_nonneg t]
  calc
    _ ≤ exp (0.3 * t) * exp (-(π / 4) * t) :=
      mul_le_mul_of_nonneg_right (hpoly.trans he) (exp_nonneg _)
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (3.04 : ℝ) ≤ π by linarith [pi_gt_d2]) ht0.le, ht0.le]

/-- The fast exponential makes the common upper estimate fit the positive window floor. -/
theorem scaled_exp_budget_le_window (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    2 * exp (-0.3 * T) * ((1.3242 * log ((q : ℝ) * T) + 6.778) * exp (-0.1598 * T)) ≤
      4.226 * (2.88 * (log ((q : ℝ) * (T + 1)) - 4.6) + 0.08) * exp (-0.1598 * (T + 21)) := by
  let W := 2.88 * (log ((q : ℝ) * (T + 1)) - 4.6) + 0.08
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog100 : 4.6 ≤ log (100 : ℝ) := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, log_pow, log_ten_eq]
    linarith [log_two_gt_d9, log_five_gt_d9]
  have hqT : (100 : ℝ) ≤ (q : ℝ) * T := by
    exact hT.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le)
  have hlog : 4.6 ≤ log ((q : ℝ) * T) :=
    hlog100.trans (log_le_log (by norm_num) hqT)
  have hm : log ((q : ℝ) * T) ≤ log ((q : ℝ) * (T + 1)) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hW : 0 ≤ W := by dsimp [W]; linarith
  have hcoef : 1.3242 * log ((q : ℝ) * T) + 6.778 ≤ 200 * W := by
    dsimp [W]
    linarith only [hlog, hm]
  have he10 : (1024 : ℝ) ≤ exp 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (show (1024 : ℝ) = 2 ^ 10 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 10)
  have he : 1024 ≤ exp (0.3 * T - 0.1598 * 21) :=
    he10.trans (exp_le_exp.mpr (by linarith))
  have hs : 400 * exp (-0.3 * T) ≤ 4.226 * exp (-0.1598 * 21) := by
    have heq : exp (-0.1598 * 21) = exp (0.3 * T - 0.1598 * 21) * exp (-0.3 * T) := by
      rw [← exp_add]
      congr 1
      ring
    rw [heq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    exact (show (400 : ℝ) ≤ 4.226 * 1024 by norm_num).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  change _ ≤ 4.226 * W * exp (-0.1598 * (T + 21))
  calc
    _ ≤ 2 * exp (-0.3 * T) * (200 * W * exp (-0.1598 * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (exp_pos _).le) (by positivity)
    _ = (400 * exp (-0.3 * T)) * W * exp (-0.1598 * T) := by ring
    _ ≤ (4.226 * exp (-0.1598 * 21)) * W * exp (-0.1598 * T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hW) (exp_pos _).le
    _ = _ := by
      rw [show (-0.1598 : ℝ) * (T + 21) = -0.1598 * 21 + -0.1598 * T by ring, exp_add]
      ring

/-- The negative ordinates for a nonpositive shift admit a faster exponential rate. -/
theorem negative_mellin_fast_decay (δ : ℝ) (hδ : δ ≤ 0) (s : ℂ) (him : s.im < 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (ht : max (4 * π ^ 2 * |δ|) 100 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤ exp (-0.4598 * |s.im|) := by
  have ht100 := (le_max_right _ _).trans ht
  have hcoef := Decomp511a.sameCoefficient_le s.re |s.im| δ hσ1 ht100
    ((le_max_left _ _).trans ht)
  have hnorm : ‖gaussianMellin δ s‖ ≤
      Decomp511a.sameCoefficient s.re |s.im| δ * exp (-(π / 4) * |s.im|) := by
    by_cases h0 : δ = 0
    · subst δ
      simpa [Decomp511a.sameCoefficient] using
        Decomp503a.zero_shift_mellin_decay s hσ0 hσ1 ht100
    · exact Decomp511a.same_sign_contour δ s hσ0 hσ1 ht100
        (mul_pos_of_neg_of_neg (lt_of_le_of_ne hδ h0) him)
  exact hnorm.trans ((mul_le_mul_of_nonneg_right hcoef (exp_nonneg _)).trans
    (fast_contour_scalar ht100))

end LeanLab.HelfgottMajor.PairingFast937
