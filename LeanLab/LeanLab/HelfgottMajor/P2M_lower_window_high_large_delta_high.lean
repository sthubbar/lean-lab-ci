/-
Ported from Prove2Me (accepted proof, Apache 2.0 per Prove2Me terms), P2M port 20261213.
Source: prove2me/LL_Gauss_lower_window_high_negative_bottom_gaussian_lower_window_high_large_delta_high.lean, written against Lean 4.33.1; adapted to the lab pin (Lean 4.35, Mathlib v4.35.0).
The source body is wrapped unchanged in `namespace LeanLab.P2M.G_lower_window_high_large_delta_high`; the final theorem is `LeanLab.P2M.G_lower_window_high_large_delta_high.solution`.
AI wrote the port wrapper.
-/
import Mathlib.Analysis.MellinTransform
import LeanLab.P2M.Defs.Def_LL_Gauss_lower_window_high_e
import LeanLab.P2M.Defs.Def_LL_Gauss_lower_window_high_gaussianMellin
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_large_delta

namespace LeanLab.P2M.G_lower_window_high_large_delta_high

open Real LL_Gauss_lower_window_high

theorem solution (δ : ℝ) (hδ : 1 ≤ |δ|)
    {t : ℝ} (hlo : -(21 / 16) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have h1 : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa only [gaussianMellin, e] using
      GaussianMellinBound.large_delta δ hδ (by linarith : -(23 / 16) ≤ t) (by linarith : t ≤ -1)
  linarith [norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))]

end LeanLab.P2M.G_lower_window_high_large_delta_high
