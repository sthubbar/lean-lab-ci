import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
The error sizes in Perelli and Pintz 1993 page 48 display 22.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Real Finset

/-- The error scale of uniform_character_explicit_formula is at most
44 times log squared of Y on the domain of PP1993 display 22.
The endpoint correction multiplier is at most one. -/
theorem pp1993_explicit_error_scale_le {q x Y d : ℝ}
    (hq : 1 ≤ q) (hqY : q ≤ Y) (hY : 2 ≤ Y) (hx : 4 ≤ x) (hxY : x ≤ 2 * Y) :
    x / Y * ((log x) ^ 2 + (log (q * (Y + 3))) ^ 2) + log x * min 1 d ≤
      44 * (log Y) ^ 2 := by
  have hYp : 0 < Y := by linarith
  have hL : 1 / 2 ≤ log Y := by
    linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2) hY]
  have hxL : log x ≤ 2 * log Y := by
    have hxpow : x ≤ Y ^ (2 : ℕ) := hxY.trans (by nlinarith)
    have h := log_le_log (by linarith : 0 < x) hxpow
    simpa [log_pow] using h
  have hsmall : Y + 3 ≤ Y ^ (3 : ℕ) := by
    calc
      _ ≤ 3 * Y := by linarith
      _ ≤ Y ^ (2 : ℕ) * Y := mul_le_mul_of_nonneg_right (by nlinarith) hYp.le
      _ = _ := by ring
  have harg : q * (Y + 3) ≤ Y ^ (4 : ℕ) :=
    (mul_le_mul hqY hsmall (by positivity) hYp.le).trans_eq (by ring)
  have hqL : log (q * (Y + 3)) ≤ 4 * log Y := by
    have h := log_le_log (by positivity : 0 < q * (Y + 3)) harg
    simpa [log_pow] using h
  have h1 := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ x)) hxL 2
  have h2 := pow_le_pow_left₀ (log_nonneg (by nlinarith : 1 ≤ q * (Y + 3))) hqL 2
  have h3 := mul_le_mul ((div_le_iff₀ hYp).2 hxY) (add_le_add h1 h2)
    (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
  have h4 := mul_le_of_le_one_right (log_nonneg (by linarith : 1 ≤ x)) (min_le_left (1 : ℝ) d)
  nlinarith only [h3, h4, hxL, mul_nonneg (show 0 ≤ log Y - 1 / 2 by linarith)
    (show 0 ≤ log Y by linarith)]

/-- In PP1993 display 22 the lower bound on the norm of each zero in the
unit height strip bounds the origin constant by a logarithmic square.
The two explicit premises are the corrected origin estimate and a
multiplicity count for the strip. -/
theorem pp1993_origin_correction_le_log_square {ι : Type*} (S : Finset ι)
    (ρ : ι → ℂ) (m : ι → ℕ) (b : ℂ) {q Y C D : ℝ}
    (hq : 1 ≤ q) (hqY : q ≤ Y) (hY : 2 ≤ Y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hnear : ∀ i ∈ S, 1 / log Y ≤ ‖ρ i‖)
    (hcount : ∑ i ∈ S, (m i : ℝ) ≤ D * log (2 * q))
    (horigin : ‖b + ∑ i ∈ S, (m i : ℂ) / ρ i‖ ≤ C * log (2 * q)) :
    ‖b‖ ≤ (4 * C + 2 * D) * (log Y) ^ 2 := by
  have hYp : 0 < Y := by linarith
  have hL : 1 / 2 ≤ log Y := by
    linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2) hY]
  have hLp : 0 < log Y := by linarith
  have hqL : log (2 * q) ≤ 2 * log Y := by
    have h := log_le_log (by positivity : 0 < 2 * q) (show 2 * q ≤ Y ^ (2 : ℕ) by nlinarith)
    simpa [log_pow] using h
  have hsum : ‖∑ i ∈ S, (m i : ℂ) / ρ i‖ ≤ D * log (2 * q) * log Y := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ S, (m i : ℝ) * log Y := by
        apply sum_le_sum
        intro i hi
        have hn := hnear i hi
        have hp := (one_div_pos.mpr hLp).trans_le hn
        have hrec : 1 / ‖ρ i‖ ≤ log Y := (div_le_iff₀ hp).2 (by
          rw [mul_comm]
          exact (div_le_iff₀ hLp).1 hn)
        rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hrec (by positivity)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcount hLp.le
  have hsplit : ‖b‖ ≤ ‖b + ∑ i ∈ S, (m i : ℂ) / ρ i‖ + ‖∑ i ∈ S, (m i : ℂ) / ρ i‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (b + ∑ i ∈ S, (m i : ℂ) / ρ i)
      (∑ i ∈ S, (m i : ℂ) / ρ i)
  have h1 := mul_le_mul_of_nonneg_left hqL hC
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqL hD) hLp.le
  have h3 := mul_nonneg (show 0 ≤ 2 * log Y - 1 by linarith) (mul_nonneg hC hLp.le)
  nlinarith only [hsplit.trans (add_le_add horigin hsum), h1, h2, h3]

end LeanLab.Halupczok2012
