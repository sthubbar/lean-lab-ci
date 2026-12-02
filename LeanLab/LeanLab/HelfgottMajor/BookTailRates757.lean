import LeanLab.HelfgottMajor.S16EnvLow
import LeanLab.HelfgottMajor.S16EnvProof
import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
The rates for Helfgott Part IV Lemma 16.14, pages 438 and 439.
The corrected formulas are those in S16LargeNumeric.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real
open S16LargeNumeric

/-- Both rates in the exponential comparisons are positive in the large height range. -/
theorem book_tail_rates_pos (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    0 < rateMain q δ T ∧ 0 < rateInv δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  let P : ℝ := (π * δ) ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  let r := T / P
  have hr : 0 < r := div_pos hT0 hP
  let w := arccos (1 / BookE.ups r) / 2
  have hTw : 4 < T * w := by
    rcases le_or_gt r 4 with hr4 | hr4
    · have hsquare : 16 * π ^ 2 * P ≤ T ^ 2 := by
        calc
          _ = (4 * π ^ 2 * |δ|) ^ 2 := by
            dsimp only [P]
            rw [mul_pow (4 * π ^ 2) |δ|, sq_abs]
            ring
          _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
      have hangle : r / 32 ≤ w := by
        dsimp [w]
        linarith [S16EnvLow.arccos_ups_lower hr hr4]
      have htr : T * (r / 32) = T ^ 2 / (32 * P) := by dsimp [r]; ring
      have hw := mul_le_mul_of_nonneg_left hangle hT0.le
      rw [htr] at hw
      have hpi : (8 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (π - 3)]
      have hscale : 4 < T ^ 2 / (32 * P) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith only [hsquare, mul_lt_mul_of_pos_right hpi hP]
      exact hscale.trans_le hw
    · have hu4 : 0 < BookE.ups 4 := by
        linarith [S16EnvProof.ups_gt_one (show (0 : ℝ) < 4 by norm_num)]
      have hu := S16EnvProof.ups_mono (show (0 : ℝ) ≤ 4 by norm_num) hr4.le
      have hangle := arccos_le_arccos (one_div_le_one_div_of_le hu4 hu)
      have h4 := S16EnvLow.arccos_ups_lower (show (0 : ℝ) < 4 by norm_num) le_rfl
      have hw : 1 / 8 ≤ w := by dsimp [w]; linarith
      linarith [mul_le_mul_of_nonneg_left hw hT0.le]
  let a : ℝ := if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0
  have hTa : T * a ≤ 1 / 2 := by
    dsimp only [a]
    split_ifs
    · apply le_of_eq
      field_simp
    · simp
  let L := log ((q : ℝ) * T / (2 * π))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (q : ℝ) * T / (2 * π))).2
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3 * (2 * π) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
      _ ≤ T := by linarith [Real.pi_lt_four]
      _ ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hL0 : 0 < L := by linarith
  have hTl : T * (1 / (T * L)) ≤ 1 := by
    rw [show T * (1 / (T * L)) = 1 / L by field_simp [hT0.ne', hL0.ne'], div_le_one hL0]
    exact hL
  have hm : 0 < T * (w - a - 1 / (T * L)) := by
    rw [mul_sub, mul_sub]
    linarith
  have hmain : 0 < rateMain q δ T := by
    change 0 < w - a - 1 / (T * L)
    exact (mul_pos_iff_of_pos_left hT0).mp hm
  have hsub : rateMain q δ T ≤ rateInv δ T := by
    change rateInv δ T - 1 / (T * L) ≤ rateInv δ T
    exact sub_le_self _ (div_nonneg zero_le_one (mul_nonneg hT0.le hL0.le))
  exact ⟨hmain, hmain.trans_le hsub⟩

end LeanLab.HelfgottMajor.BookTail757
