import LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line
import Mathlib

/-!
# Wiring of the theta limit, burst-20261129 S1, step theta-limit-split-p4

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, Stirling 3.41 for
log Gamma at 1/4 + iT/2; Whittaker and Watson 12.32 and 12.33.

`SPLIT_S1_theta_limit.theta_limit_of` proves the statement of the LEAF `BookZeroS1127c.theta_limit`
from the LEAF `SPLIT_S1_theta_limit.binet_J_line_limit`. That LEAF has the PROVED twin
`SPLIT_S1_binet_J_line.binet_J_line_limit_of`, which imports the theta file, so the LEAF cannot be
closed in place without an import cycle. This file repeats the proof of `theta_limit_of` word for
word with the twin in place of the LEAF, so `theta_limit_wired` has the statement of
`BookZeroS1127c.theta_limit`, checked by `rfl`, and no sorry in its dependencies.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_S1_theta_limit_wired
open Complex Filter Topology MeasureTheory Set LeanLab.HelfgottMajor.BookZeroS1127b
open LeanLab.HelfgottMajor.SPLIT_S1_theta_limit

/-- Twin of `BookZeroS1127c.theta_limit`, PROVED with no open LEAF: the proof of
`SPLIT_S1_theta_limit.theta_limit_of` with `SPLIT_S1_binet_J_line.binet_J_line_limit_of` in place of
the LEAF `binet_J_line_limit`. -/
theorem theta_limit_wired : Tendsto (fun T : ℝ => rsTheta T -
    (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  have hpt : ∀ t : ℝ, (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 =
      (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 -
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro t
    have hb := LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) (path_re_pos t)
    rw [← Complex.digamma_def, hb]
    generalize Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) = A
    generalize (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))) = J
    simp [Complex.sub_re, Complex.mul_re]
    ring
  have hsplit : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) =
      (∫ t in (0 : ℝ)..T, (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) -
      ∫ t in (0 : ℝ)..T,
        (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro T
    have hsub := intervalIntegral.integral_sub (cont_g.intervalIntegrable (μ := volume) 0 T)
      (LeanLab.HelfgottMajor.BookZeroS1127c.cont_f.intervalIntegrable (μ := volume) 0 T)
    have hcongr : (∫ t in (0 : ℝ)..T,
        ((Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
          1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 -
        (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2)) =
        ∫ t in (0 : ℝ)..T,
          (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [hpt t]
      ring
    rw [← hcongr, hsub]
    ring
  have hlim := stirling_main_limit.sub
    LeanLab.HelfgottMajor.SPLIT_S1_binet_J_line.binet_J_line_limit_of
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hlog : Real.log (T / 2) = Real.log (T / (2 * Real.pi)) + Real.log Real.pi := by
    rw [← Real.log_mul (by positivity) Real.pi_pos.ne']
    congr 1
    field_simp
  rw [rsTheta, hsplit T, stirling_main_integral T, hlog]
  ring

example : type_of% @theta_limit_wired =
    type_of% @LeanLab.HelfgottMajor.BookZeroS1127c.theta_limit := rfl

end LeanLab.HelfgottMajor.SPLIT_S1_theta_limit_wired
