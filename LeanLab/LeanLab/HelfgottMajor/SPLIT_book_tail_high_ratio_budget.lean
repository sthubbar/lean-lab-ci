import LeanLab.HelfgottMajor.GaussOppDeepS1
import LeanLab.HelfgottMajor.S16EnvProof
import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
The large ratio part of the scalar Gaussian tail comparison.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real S16LargeSide S16LargeCount S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV page 431 and pages 437 to 439,
Lemmas 16.9 and 16.14. When the saddle ratio is at least three, the book
tangent integral and endpoint fit inside the exponential budget in P0014
page 41 display 4.36. The error ceiling covers both one sided counts. -/
theorem book_tail_high_ratio_budget (q : ℕ) [NeZero q] (δ T B : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (hr : 3 ≤ T / (π * δ) ^ 2)
    (hB : B ≤ 0.17 * log ((q : ℝ) * T) + 3.389) :
    bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      4 * exp (-0.1598 * T) * log (q * T / (2 * π)) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 1 ≤ L := by
    have harg : (3 : ℝ) ≤ (q : ℝ) * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pi_lt_four]
    change 1 ≤ log ((q : ℝ) * T / (2 * π))
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (exp_one_lt_three.le.trans harg)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have he2 : 7 ≤ exp (2 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9, sq_nonneg (exp 1 - 2.7)]
  have hlogπ : log (2 * π) ≤ 2 := by
    rw [log_le_iff_le_exp (by positivity)]
    linarith [pi_lt_d4]
  have hlogqT : log ((q : ℝ) * T) = L + log (2 * π) := by
    have hqt0 := hT0.trans_le hqT
    change _ = log ((q : ℝ) * T / (2 * π)) + _
    rw [log_div hqt0.ne' (by positivity)]
    ring
  have hB' : B ≤ 3.9 * L := by
    rw [hlogqT] at hB
    linarith only [hB, hL, hlogπ]
  let r := T / (π * δ) ^ 2
  have hr0 : 0 < r := by change 0 < T / (π * δ) ^ 2; linarith only [hr]
  have hEr : (0.18 : ℝ) ≤ BookE.E r := GaussOppDeepS1.E_ge_of_three_le hr
  have hD : (0.18 : ℝ) ≤ arccos (1 / BookE.ups r) / 2 := by
    have h := div_nonneg (sub_nonneg.mpr (S16EnvProof.ups_gt_one hr0).le) hr0.le
    unfold BookE.E at hEr
    linarith only [hEr, h]
  have hk : (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) ≤ 0.005 := by
    split_ifs
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · norm_num
  have hlogRate : 1 / (T * L) ≤ 0.01 := by
    rw [div_le_iff₀ (mul_pos hT0 hL0)]
    have h := mul_le_mul_of_nonneg_left hL hT0.le
    nlinarith only [h100, h]
  let S := rateInv δ T
  let R := rateMain q δ T
  have hS : (0.16 : ℝ) ≤ S := by
    change _ ≤ arccos (1 / BookE.ups r) / 2 - _
    linarith only [hD, hk]
  have hR : (0.16 : ℝ) ≤ R := by
    change _ ≤ arccos (1 / BookE.ups r) / 2 - _ - 1 / (T * L)
    linarith only [hD, hk, hlogRate]
  have hS0 : 0 < S := by linarith only [hS]
  have hR0 : 0 < R := by linarith only [hR]
  have hdensity : L / (2 * π * R) ≤ 1.05 * L := by
    have h : (0.96 : ℝ) ≤ 2 * π * R := by
      calc (0.96 : ℝ) = 6 * 0.16 := by norm_num
        _ ≤ 2 * π * R := mul_le_mul (by linarith [pi_gt_three]) hR (by norm_num) (by positivity)
    calc
      L / (2 * π * R) ≤ L / 0.96 := div_le_div_of_nonneg_left hL0.le (by norm_num) h
      _ ≤ 1.05 * L := by
        rw [div_eq_mul_inv, mul_comm L]
        exact mul_le_mul_of_nonneg_right (by norm_num) hL0.le
  have hinverse : 1 / (4 * T * S) ≤ 0.016 * L := by
    have h : (64 : ℝ) ≤ 4 * T * S := by
      calc (64 : ℝ) = 400 * 0.16 := by norm_num
        _ ≤ 4 * T * S := mul_le_mul (by linarith) hS (by norm_num) (by positivity)
    calc
      1 / (4 * T * S) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) h
      _ ≤ 0.016 * L := by linarith
  have hsum : L / (2 * π * R) + 1 / (4 * T * S) + 2 * B ≤ 9 * L := by
    linarith only [hdensity, hinverse, hB', hL]
  have hφ : bookEnv δ T ≤ 3 * exp (-0.18 * T) := by
    have hfac : 1 + 5.6 / T ≤ (1.056 : ℝ) := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6)
        (by norm_num : (0 : ℝ) < 100) h100
      linarith
    have hroot : √(2 * π) ≤ (2.6 : ℝ) := by
      exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
    have hmin0 : 0 ≤ min 1 (√T / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
    have hfac0 : 0 ≤ 1 + 5.6 / T := by positivity
    have hrate : exp (-BookE.E r * T) ≤ exp (-0.18 * T) :=
      exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hEr hT0.le])
    change (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) *
        exp (-BookE.E r * T) ≤ _
    calc
      _ ≤ (1.056 * (2.6 * 1)) * exp (-0.18 * T) := by
        gcongr <;> exact min_le_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (exp_nonneg _)
  have hdecay : exp (-0.18 * T) ≤ (1 / 7) * exp (-0.1598 * T) := by
    have h : exp (-0.0202 * T) ≤ (1 : ℝ) / 7 := by
      refine (exp_le_exp.mpr (by linarith : -0.0202 * T ≤ -2)).trans ?_
      rw [exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) he2
    rw [show -0.18 * T = -0.0202 * T + -0.1598 * T by ring, exp_add]
    exact mul_le_mul_of_nonneg_right h (exp_nonneg _)
  have hφ0 := bookEnv_nonneg δ hT0
  change bookEnv δ T * (L / (2 * π * R) + 1 / (4 * T * S)) + 2 * bookEnv δ T * B ≤ _
  calc
    _ = bookEnv δ T * (L / (2 * π * R) + 1 / (4 * T * S) + 2 * B) := by ring
    _ ≤ bookEnv δ T * (9 * L) := mul_le_mul_of_nonneg_left hsum hφ0
    _ ≤ (3 * exp (-0.18 * T)) * (9 * L) :=
      mul_le_mul_of_nonneg_right hφ (by positivity)
    _ ≤ (3 * ((1 / 7) * exp (-0.1598 * T))) * (9 * L) := by gcongr
    _ = (27 / 7) * exp (-0.1598 * T) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (exp_nonneg _)) hL0.le

end LeanLab.HelfgottMajor
