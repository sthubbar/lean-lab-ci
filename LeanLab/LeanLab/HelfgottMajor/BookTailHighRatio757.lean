import LeanLab.HelfgottMajor.BookTailRates757
import LeanLab.HelfgottMajor.BookT143All

/-!
The exponential part of the corrected scalar comparison in Helfgott Major arcs page 41,
Lemma 4.5, using the envelope on book Part IV page 437, display 16.34.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

/-- For ratio at least two, the exponential term alone pays the integral and boundary budget. -/
theorem large_scalar_exp_of_high_ratio (q : ℕ) [NeZero q] (δ T B : ℝ)
    (hδ : δ ≠ 0) (hT : 100 ≤ T) (hr : 2 * (π * δ) ^ 2 ≤ T)
    (hB : 2 * B ≤ 4.2 * log ((q : ℝ) * T / (2 * π))) :
    bookEnv δ T * (log ((q : ℝ) * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * log ((q : ℝ) * T / (2 * π)) / (2 * π * 0.1598)) := by
  have hT0 : 0 < T := by linarith
  let r := T / (π * δ) ^ 2
  have hr2 : 2 ≤ r := (le_div_iff₀ (by positivity)).2 hr
  let L := log ((q : ℝ) * T / (2 * π))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL : 2 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (q : ℝ) * T / (2 * π))).2
    rw [le_div_iff₀ (by positivity)]
    have he2 : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      have he := Real.exp_one_lt_d9
      nlinarith [mul_nonneg (show 0 ≤ 3 - exp 1 by linarith) (show 0 ≤ 3 + exp 1 by positivity)]
    calc
      _ ≤ 9 * (2 * π) := mul_le_mul_of_nonneg_right he2 (by positivity)
      _ ≤ T := by linarith [Real.pi_lt_four]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hL0 : 0 < L := by linarith
  have hu2 : 0 < BookE.ups 2 :=
    zero_lt_one.trans (S16EnvProof.ups_gt_one (show (0 : ℝ) < 2 by norm_num))
  have hangle : 1 / 8 ≤ arccos (1 / BookE.ups r) := by
    have hm := S16EnvProof.ups_mono (show (0 : ℝ) ≤ 2 by norm_num) hr2
    have ha := arccos_le_arccos (one_div_le_one_div_of_le hu2 hm)
    linarith [S16EnvLow.arccos_ups_lower (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≤ 4 by norm_num)]
  have hInv : 0.0575 ≤ rateInv δ T := by
    change 0.0575 ≤ arccos (1 / BookE.ups r) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0)
    have hbound : 1 / (2 * T) ≤ 0.005 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    split_ifs <;> linarith
  have hden : 100 ≤ T * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith) hT0.le]
  have hMain : 0.0475 ≤ rateMain q δ T := by
    change 0.0475 ≤ rateInv δ T - 1 / (T * L)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hden
    linarith
  have hMain0 : 0 < rateMain q δ T := (show (0 : ℝ) < 0.0475 by norm_num).trans_le hMain
  have hInv0 : 0 < rateInv δ T := (show (0 : ℝ) < 0.0575 by norm_num).trans_le hInv
  have hMainPart : L / (2 * π * rateMain q δ T) ≤ 3.6 * L := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * π * rateMain q δ T)).2
    have hdenom : 0.285 ≤ 2 * π * rateMain q δ T := by
      calc
        _ = 6 * 0.0475 := by norm_num
        _ ≤ _ := mul_le_mul (by linarith [Real.pi_gt_three]) hMain (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hdenom hL0.le]
  have hInvPart : 1 / (4 * T * rateInv δ T) ≤ 0.025 * L := by
    have hdenom : 23 ≤ 4 * T * rateInv δ T := by
      calc
        _ = (400 : ℝ) * 0.0575 := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) hInv (by norm_num) (by positivity)
    have hf := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 23) hdenom
    linarith
  have hEnv : bookEnv δ T ≤ 3 * exp (-0.19 * T) := by
    have hE : 0.19 ≤ BookE.E r := by
      have ht : (0.665 : ℝ) ≤ arctan 0.78614 :=
        BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])
      have hb := BookT143Range.E_at (b := 2) (sL := 2.23606) (sU := 2.23607)
        (XL := 0.78614) (uU := 1.27203) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
      have hm := BookT143All.E_mono (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show r ∈ Set.Ioi (0 : ℝ) from (by linarith : 0 < r)) hr2
      linarith
    have hcoef : 1 + 5.6 / T ≤ 1.056 := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6) (by norm_num : (0 : ℝ) < 100) hT
      linarith
    have hroot : √(2 * π) ≤ 2.83 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hmin : min 1 (√T / (2 * π * |δ|)) ≤ 1 := min_le_left _ _
    have hmult : √(2 * π) * min 1 (√T / (2 * π * |δ|)) ≤ 2.83 := by
      exact (mul_le_mul_of_nonneg_left hmin (sqrt_nonneg _)).trans (by simpa using hroot)
    unfold bookEnv
    have htop : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤ 3 := by
      have hm : 0 ≤ min 1 (√T / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
      exact (mul_le_mul hcoef hmult (by positivity) (by norm_num)).trans (by norm_num)
    have hExp : exp (-BookE.E (T / (π * δ) ^ 2) * T) ≤ exp (-0.19 * T) := by
      apply exp_le_exp.2
      change -BookE.E r * T ≤ -0.19 * T
      nlinarith [mul_le_mul_of_nonneg_right hE hT0.le]
    exact mul_le_mul htop hExp (exp_pos _).le (by norm_num)
  have hExp : exp (-0.19 * T) ≤ 0.051 * exp (-0.1598 * T) := by
    rw [show -0.19 * T = -0.0302 * T + -0.1598 * T by ring, exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h := (exp_le_exp.2 (show -0.0302 * T ≤ -3 by linarith))
    refine h.trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h3 : (2.7 : ℝ) ^ 3 ≤ exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    linarith
  have hE : bookEnv δ T ≤ 3 * (0.051 * exp (-0.1598 * T)) :=
    hEnv.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))
  have hbudget : L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B ≤ 8 * L := by
    linarith
  calc
    _ = bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B) := by ring
    _ ≤ bookEnv δ T * (8 * L) := mul_le_mul_of_nonneg_left hbudget (S16LargeCount.bookEnv_nonneg δ hT0)
    _ ≤ (3 * (0.051 * exp (-0.1598 * T))) * (8 * L) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ ≤ _ := by
      have hdiv : (1.224 : ℝ) ≤ (4.226 - 1 / 10 ^ 6) / (2 * π * 0.1598) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four]
      change _ ≤ (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598))
      calc
        _ = 1.224 * (exp (-0.1598 * T) * L) := by ring
        _ ≤ ((4.226 - 1 / 10 ^ 6) / (2 * π * 0.1598)) * (exp (-0.1598 * T) * L) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = _ := by ring

end LeanLab.HelfgottMajor.BookTail757
