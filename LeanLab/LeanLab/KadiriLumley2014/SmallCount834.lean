/-
P0059 pages 5 and 6 Theorem 2.4 and page 11 Theorem 3.2.
Initial zero-free and inclusive Rosser bounds from the first-zero certificate.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.CountEndpoint399
import LeanLab.KadiriLumley2014.SmallRosserCount807
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace LeanLab.KadiriLumley2014.Task834

open Real Complex Task259 Task399

/-- Page 6 display 2.32, in the inclusive count convention.
From 2 to 14 the inclusive zero count is zero and satisfies Rosser's bound. -/
theorem inclusive_rosser_bound_through_14 {T : ℝ} (hT : 2 ≤ T) (hTop : T ≤ 14) :
    |inclusiveCount T - countMain T| ≤ countRemainder T := by
  have hle := inclusiveCount_le_zeroCount (show T < 14.134 by linarith)
  rw [Task807.zeroCount_eq_zero_through_14_134 (le_refl _)] at hle
  have hzero := Task807.zeroCount_eq_zero_through_14_134 (show T ≤ 14.134 by linarith)
  have heq := le_antisymm hle (hzero ▸ zeroCount_le_inclusive T)
  rw [heq, ← hzero]
  exact Task807.rosser_bound_through_14_134 hT (by linarith)

/-- Page 6 display 2.31 and page 11 Theorem 3.2 part c, restricted to heights
through 14.2. The critical-line certificate excludes the zero-free region. -/
theorem zero_free_region_through_14_2 (z : ℂ) (hlo : 2 ≤ |z.im|) (hhi : |z.im| ≤ 14.2)
    (hre : 1 - 1 / (5.69693 * Real.log |z.im|) ≤ z.re) : riemannZeta z ≠ 0 := by
  have hlog : (1 / 2 : ℝ) < Real.log |z.im| :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hlo)
  have hden : 2 < 5.69693 * Real.log |z.im| := by linarith
  have hfrac : 1 / (5.69693 * Real.log |z.im|) < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hhalf : (1 / 2 : ℝ) < z.re := by linarith
  intro hz
  have htop : z.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  by_cases him : 0 ≤ z.im
  · rw [abs_of_nonneg him] at hhi
    linarith [Task807.verified_height_through_14_2 z hz (by linarith) htop.le him hhi]
  · have hneg : z.im < 0 := lt_of_not_ge him
    rw [abs_of_neg hneg] at hhi
    have hconj : riemannZeta (starRingEnd ℂ z) = 0 := by
      rw [riemannZeta_conj, hz, map_zero]
    have h := Task807.verified_height_through_14_2 (starRingEnd ℂ z) hconj
      (by simp only [Complex.conj_re]; linarith) (by simpa using htop.le)
      (by simp only [Complex.conj_im]; linarith) (by simpa using hhi)
    simp only [Complex.conj_re] at h
    linarith

end LeanLab.KadiriLumley2014.Task834
