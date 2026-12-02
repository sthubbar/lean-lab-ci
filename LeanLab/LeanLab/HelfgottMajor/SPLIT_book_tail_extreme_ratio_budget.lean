import LeanLab.HelfgottMajor.SPLIT_book_tail_high_ratio_budget
import LeanLab.HelfgottMajor.SPLIT_book_tail_low_ratio_budget

/-!
The closed form tail comparison outside the middle saddle ratios.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real S16LargeSide S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 431 and 437 to 439,
Lemmas 16.9 and 16.14. The two closed form budgets from P0014 pages 41 and 42
absorb the tangent integral and endpoint when the saddle ratio is at most one
quarter or at least three. The explicit error ceiling covers the two counts. -/
theorem book_tail_extreme_ratio_budget (q : ℕ) [NeZero q] (δ T B : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hr : T / (π * δ) ^ 2 ≤ 1 / 4 ∨ 3 ≤ T / (π * δ) ^ 2)
    (hB : B ≤ 0.17 * log ((q : ℝ) * T) + 3.389) :
    bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) *
          (exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) *
          (log (q * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) /
            (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le
  let L := log (q * T / (2 * π))
  have hL : 1 ≤ L := by
    have harg : (3 : ℝ) ≤ (q : ℝ) * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pi_lt_four]
    change 1 ≤ log ((q : ℝ) * T / (2 * π))
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (exp_one_lt_three.le.trans harg)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let p := (π * δ) ^ 2
  let r := T / p
  let a := 0.1065 / p
  have hp : 0 < p := sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ)
  have hr0 : 0 < r := div_pos hT0 hp
  have hrT : 144 ≤ r * T :=
    (show (144 : ℝ) ≤ 16 * π ^ 2 by nlinarith [pi_gt_three]).trans
      (book_tail_ratio_mul_cutoff δ T hδ ((le_max_left _ _).trans hT))
  let C := 2 * π * (0.1598 : ℝ)
  let A := exp (-0.1598 * T) * L / C
  let G := exp (-a * T ^ 2) * (L / (2 * π)) *
    ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))
  have hC : 0 < C := by dsimp [C]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA : 4 * exp (-0.1598 * T) * L ≤ (4.226 - 1 / 10 ^ 6) * A := by
    have hcoef : 4 * C ≤ 4.226 - 1 / 10 ^ 6 := by dsimp [C]; linarith [pi_lt_d4]
    calc
      _ = (4 * C) * A := by dsimp [A]; field_simp [hC.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hA0
  let F := 1 - 1 / (0.213 * r * T)
  have hF : (29 : ℝ) / 30 ≤ F := by
    have hDen : (30 : ℝ) ≤ 0.213 * r * T := by linarith only [hrT]
    have hInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 30) hDen
    dsimp [F]
    linarith only [hInv]
  have hGform : G = exp (-0.1065 * r * T) * (L / r) * (F / (2 * π * 0.213)) := by
    have h1 : -a * T ^ 2 = -0.1065 * r * T := by dsimp [a, r]; ring
    have h2 : 2 * a * T ^ 2 = 0.213 * r * T := by dsimp [a, r]; ring
    have h3 : 2 * a * T = 0.213 * r := by dsimp [a, r]; ring
    dsimp only [G, F]
    rw [h1, h2, h3]
    field_simp [pi_ne_zero, hr0.ne'] <;> ring
  have hG : 2 * exp (-0.1065 * r * T) * (L / r) ≤ 4.226 * G := by
    have hcoef : 2 ≤ 4.226 * (F / (2 * π * 0.213)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [hF, pi_lt_four]
    rw [hGform]
    calc
      _ ≤ (4.226 * (F / (2 * π * 0.213))) * exp (-0.1065 * r * T) * (L / r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (exp_nonneg _)) (by positivity)
      _ = _ := by ring
  have hG0 : 0 ≤ 4.226 * G := (by positivity : 0 ≤ 2 * exp (-0.1065 * r * T) * (L / r)).trans hG
  change _ ≤ (4.226 - 1 / 10 ^ 6) * A + 4.226 * G
  rcases hr with hlow | hhigh
  · have he2 : 7 ≤ exp (2 : ℝ) := by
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
    exact (book_tail_low_ratio_budget q δ T B hδ hT hlow hL hB').trans
      (hG.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) hA0)))
  · exact (book_tail_high_ratio_budget q δ T B hδ hT hhigh hB).trans
      (hA.trans (le_add_of_nonneg_right hG0))

end LeanLab.HelfgottMajor
