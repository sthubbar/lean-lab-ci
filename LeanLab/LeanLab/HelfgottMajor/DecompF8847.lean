import LeanLab.HelfgottMajor.BookZeroBW1123
import LeanLab.HelfgottMajor.BookContour756
import LeanLab.HelfgottMajor.BookGamma756
import LeanLab.HelfgottMajor.BookPath756
import LeanLab.HelfgottMajor.BookZeroS1127
import Mathlib

/-!
# Decomposition of `hsw_S` (Hasanalizade-Shen-Wong Corollary 1.4, second bound)

Source: Hasanalizade, Shen, Wong, J. Number Theory 235, 2022, Corollary 1.4, journal page 222,
second member of the minimum: |S(T)| ≤ 0.1095 log T + 0.2042 log log T + 3.0305 for T ≥ e.
Here we prove it for T ≥ 14 off ordinates.

The proof follows the paper's structure:
1. For T ≤ 30610046000, use the computational bound |S(T)| ≤ 2.5167 (Platt's zeros, Bellotti-Wong (1.7)).
2. For T ≥ 30610046000, use the analytic bound from Theorem 1.3 with parameters from Table 2 row 2:
   C₁ = 0.109410, C₂ = 0.204142, C₃' = 3.030486.
3. The Lean statement uses rounded-up constants 0.1095, 0.2042, 3.0305 which are slightly weaker.
4. The computational bound 2.5167 is dominated by the target bound for all T ≥ 14.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8847
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- LEAF: Computational bound for S(T) up to T₀ = 30610046000.
This is the Bellotti-Wong bound (1.7) from Platt's zero database:
|S(T)| ≤ 2.5167 for 0 ≤ T ≤ 30610046000.
Restated for T ≥ 14 off ordinates. -/
theorem hsw_S_low {T : ℝ} (hT : 14 ≤ T) (hT₁ : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  exact bw_S_low hT hT₁ hord

/-- LEAF: Analytic bound for S(T) for T ≥ T₀ with exact HSW constants from Table 2 row 2.
Theorem 1.3 with c = 1.025253504, r = 1.182375395, η = 0.009944751381 gives:
C₁ = 0.109410, C₂ = 0.204142, C₃' = 3.030486.
|S(T)| ≤ 0.109410 log T + 0.204142 log log T + 3.030486 for T ≥ 30610046000. -/
theorem hsw_S_high_exact {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by
  simpa using hsw_S_high hT hord

/-- LEAF: The rounded-up constants dominate the exact HSW constants for T ≥ T₀.
0.109410 log T + 0.204142 log log T + 3.030486 ≤ 0.1095 log T + 0.2042 log log T + 3.0305
for all T ≥ 30610046000. -/
theorem hsw_constants_rounding {T : ℝ} (hT : 30610046000 ≤ T) :
    0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486
      ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  obtain ⟨hL, hLL⟩ := log_bounds_T0 hT
  nlinarith [hL, hLL]

/-- LEAF: The computational bound 2.5167 is dominated by the target bound for 14 ≤ T ≤ T₀.
2.5167 ≤ 0.1095 log T + 0.2042 log log T + 3.0305 for all T ∈ [14, 30610046000]. -/
theorem hsw_low_dominated {T : ℝ} (hT : 14 ≤ T) (hT₁ : T ≤ 30610046000) :
    (2.5167 : ℝ) ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  have hT0 : 0 < T := by linarith
  have hlog2 : (2 : ℝ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    calc Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
      _ ≤ 14 := by norm_num
      _ ≤ T := hT
  have hloglog0 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
  nlinarith [hlog2, hloglog0, hT₁]

/-- Assembly theorem: HSW bound for all T ≥ 14 off ordinates.
|S(T)| ≤ 0.1095 log T + 0.2042 log log T + 3.0305.
Proved by combining the computational bound (T ≤ T₀) and analytic bound (T ≥ T₀). -/
theorem hsw_S_F8847 {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  by_cases hT₀ : T ≤ 30610046000
  · -- Case: 14 ≤ T ≤ 30610046000
    have h₁ : |zetaS T| ≤ 2.5167 := hsw_S_low hT hT₀ hord
    have h₂ : (2.5167 : ℝ) ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 :=
      hsw_low_dominated hT hT₀
    linarith
  · -- Case: T > 30610046000
    have hT' : 30610046000 ≤ T := by linarith
    have h₁ : |zetaS T| ≤ 0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 :=
      hsw_S_high_exact hT' hord
    have h₂ : 0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486
      ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 :=
      hsw_constants_rounding hT'
    linarith

end LeanLab.HelfgottMajor.DecompF8847
