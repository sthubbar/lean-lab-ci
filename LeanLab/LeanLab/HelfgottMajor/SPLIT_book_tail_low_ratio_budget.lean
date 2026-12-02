import LeanLab.HelfgottMajor.GaussOppSmallS1
import LeanLab.HelfgottMajor.S16EnvLow
import LeanLab.HelfgottMajor.S16LargeNumeric
import LeanLab.HelfgottMajor.SPLIT_book_tail_ratio_mul_cutoff

/-!
The small ratio part of the scalar Gaussian tail comparison.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real S16LargeSide S16LargeCount S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV page 431 and pages 437 to 439,
Lemmas 16.9 and 16.14. For saddle ratio at most one quarter, the tangent
integral and endpoint are bounded by a Gaussian with the exponent of
P0014 page 41 display 4.34. The count error is an explicit scalar input. -/
theorem book_tail_low_ratio_budget (q : ℕ) [NeZero q] (δ T B : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (hr : T / (π * δ) ^ 2 ≤ 1 / 4)
    (hL : 1 ≤ log (q * T / (2 * π)))
    (hB : B ≤ 3.9 * log (q * T / (2 * π))) :
    bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      2 * exp (-0.1065 * (T / (π * δ) ^ 2) * T) *
        (log (q * T / (2 * π)) / (T / (π * δ) ^ 2)) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  let p := (π * δ) ^ 2
  let r := T / p
  let L := log (q * T / (2 * π))
  let R := rateMain q δ T
  let S := rateInv δ T
  change r ≤ 1 / 4 at hr
  change 1 ≤ L at hL
  change B ≤ 3.9 * L at hB
  have hp : 0 < p := sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ)
  have hr0 : 0 < r := div_pos hT0 hp
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hrT : 144 ≤ r * T :=
    (show (144 : ℝ) ≤ 16 * π ^ 2 by nlinarith [pi_gt_three]).trans
      (book_tail_ratio_mul_cutoff δ T hδ ((le_max_left _ _).trans hT))
  have hTinv : 1 / T ≤ r / 144 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]
    simpa using hrT
  have hk : (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) ≤ r / 288 := by
    split_ifs
    · rw [show (1 : ℝ) / (2 * T) = (1 / T) / 2 by field_simp]
      linarith only [hTinv]
    · positivity
  have hlogRate : 1 / (T * L) ≤ r / 144 := by
    refine (one_div_le_one_div_of_le hT0 ?_).trans hTinv
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hT0.le
  have hD : r / 32 ≤ arccos (1 / BookE.ups r) / 2 := by
    linarith only [S16EnvLow.arccos_ups_lower hr0 (by linarith only [hr])]
  have hS : r / 48 ≤ S := by
    change _ ≤ arccos (1 / BookE.ups r) / 2 - _
    linarith only [hD, hk, hr0]
  have hR : r / 48 ≤ R := by
    change _ ≤ arccos (1 / BookE.ups r) / 2 - _ - 1 / (T * L)
    linarith only [hD, hk, hlogRate]
  have hdensity : L / (2 * π * R) ≤ 8 * (L / r) := by
    have hden : r / 8 ≤ 2 * π * R := by
      calc
        r / 8 = 6 * (r / 48) := by ring
        _ ≤ 2 * π * R := mul_le_mul (by linarith [pi_gt_three]) hR (by positivity) (by positivity)
    calc
      L / (2 * π * R) ≤ L / (r / 8) := div_le_div_of_nonneg_left hL0.le (by positivity) hden
      _ = _ := by field_simp <;> ring
  have hinv : 1 / (4 * T * S) ≤ L / r := by
    have h := mul_le_mul (by linarith : (400 : ℝ) ≤ 4 * T) hS (by positivity) (by positivity)
    calc
      1 / (4 * T * S) ≤ 1 / r := one_div_le_one_div_of_le hr0 (by linarith only [h, hr0])
      _ ≤ L / r := div_le_div_of_nonneg_right hL hr0.le
  have hB' : 2 * B ≤ 2 * (L / r) := by
    refine (show 2 * B ≤ 7.8 * L by linarith).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hr0]
    have h : (7.8 : ℝ) * r ≤ 2 := by linarith only [hr]
    nlinarith only [mul_le_mul_of_nonneg_right h hL0.le]
  have hsum : L / (2 * π * R) + 1 / (4 * T * S) + 2 * B ≤ 11 * (L / r) := by
    linarith only [hdensity, hinv, hB']
  have hEr : 0.1197 * r ≤ BookE.E r := GaussOppSmallS1.E_ge_small hr0 hr
  have hφ : bookEnv δ T ≤ 0.7 * exp (-0.1197 * r * T) := by
    have hfac : 1 + 5.6 / T ≤ (1.056 : ℝ) := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6)
        (by norm_num : (0 : ℝ) < 100) h100
      linarith
    have hroot : √(2 * π) ≤ (2.6 : ℝ) :=
      sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
    have hmin : min 1 (√T / (2 * π * |δ|)) ≤ (1 : ℝ) / 4 := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hTp : T ≤ (1 / 4) * p := (div_le_iff₀ hp).mp hr
      have heq : (1 / 4 * (2 * π * |δ|)) ^ 2 = (1 / 4) * p := by
        dsimp [p]
        rw [mul_pow, mul_pow, sq_abs]
        ring
      exact sqrt_le_iff.mpr ⟨by positivity, by rw [heq]; exact hTp⟩
    have hmin0 : 0 ≤ min 1 (√T / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
    have hrate : exp (-BookE.E r * T) ≤ exp (-0.1197 * r * T) :=
      exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hEr hT0.le])
    change (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) *
        exp (-BookE.E r * T) ≤ _
    calc
      _ ≤ (1.056 * (2.6 * (1 / 4))) * exp (-0.1197 * r * T) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (exp_nonneg _)
  have hdecay : exp (-0.1197 * r * T) ≤ (1 / 4) * exp (-0.1065 * r * T) := by
    have h : exp (-0.0132 * r * T) ≤ (1 : ℝ) / 4 := by
      refine (exp_le_exp.mpr (by linarith only [hrT] : -0.0132 * r * T ≤ -1.9)).trans ?_
      rw [exp_neg]
      have h4 : (4 : ℝ) ≤ exp 1.9 := by
        linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.9)]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
    rw [show -0.1197 * r * T = -0.0132 * r * T + -0.1065 * r * T by ring, exp_add]
    exact mul_le_mul_of_nonneg_right h (exp_nonneg _)
  have hφ0 := bookEnv_nonneg δ hT0
  change bookEnv δ T * (L / (2 * π * R) + 1 / (4 * T * S)) + 2 * bookEnv δ T * B ≤
    2 * exp (-0.1065 * r * T) * (L / r)
  calc
    _ = bookEnv δ T * (L / (2 * π * R) + 1 / (4 * T * S) + 2 * B) := by ring
    _ ≤ bookEnv δ T * (11 * (L / r)) := mul_le_mul_of_nonneg_left hsum hφ0
    _ ≤ (0.7 * exp (-0.1197 * r * T)) * (11 * (L / r)) :=
      mul_le_mul_of_nonneg_right hφ (by positivity)
    _ ≤ (0.7 * ((1 / 4) * exp (-0.1065 * r * T))) * (11 * (L / r)) := by gcongr
    _ = (77 / 40) * exp (-0.1065 * r * T) * (L / r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (exp_nonneg _)) (by positivity)

end LeanLab.HelfgottMajor
