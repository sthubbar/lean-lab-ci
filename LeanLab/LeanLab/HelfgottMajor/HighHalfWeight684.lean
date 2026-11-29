import Mathlib

/-!
Scalar audit of the signed weight before book Part IV display 16.26 on pages 433 and 434.
The positive part transfer has the reverse inequality for a nonnegative continuous profile.
It is an equality when the conductor is at least seven.
These are supporting statements. The sealed sampling declarations stay unchanged.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.HighHalfWeight684
open Real MeasureTheory Set

/-- The positive part leaves the mean weight integral unchanged for conductors at least seven.
Source book Part IV pages 433 and 434, the logarithmic main weight before display 16.26. -/
theorem positive_part_integral_eq_of_seven_le (f : ℝ → ℝ) (q : ℕ) (hq : 7 ≤ q)
    (T : ℝ) (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, f t * max (log ((q : ℝ) * t / (2 * π))) 0) =
      ∫ t in (1 : ℝ)..T, f t * log ((q : ℝ) * t / (2 * π)) := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  have hqR : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have hqt : (q : ℝ) ≤ (q : ℝ) * t := by
    nlinarith [ht.1]
  have hlog : 0 ≤ log ((q : ℝ) * t / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
    linarith [Real.pi_lt_d2]
  dsimp only
  rw [max_eq_left hlog]

/-- The signed main weight is at most its positive part for a continuous nonnegative profile.
This is the valid inequality direction for the transfer audited on book pages 433 and 434. -/
theorem signed_integral_le_positive_part (f : ℝ → ℝ) (hf : Continuous f)
    (hfn : ∀ t : ℝ, 0 ≤ f t) (q : ℕ) [NeZero q] (T : ℝ) (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, f t * log ((q : ℝ) * t / (2 * π))) ≤
      ∫ t in (1 : ℝ)..T, f t * max (log ((q : ℝ) * t / (2 * π))) 0 := by
  have hlog : ContinuousOn (fun t : ℝ => log ((q : ℝ) * t / (2 * π))) (Icc 1 T) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.log (by fun_prop)
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    exact ne_of_gt (div_pos (mul_pos hq (by linarith [ht.1])) (by positivity))
  apply intervalIntegral.integral_mono_on hT
    ((hf.continuousOn.mul hlog).intervalIntegrable_of_Icc hT)
    ((hf.continuousOn.mul (hlog.sup continuousOn_const)).intervalIntegrable_of_Icc hT)
  intro t ht
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hfn t)

end LeanLab.HelfgottMajor.HighHalfWeight684
