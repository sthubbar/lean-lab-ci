/-
Ported from Prove2Me (accepted proof, Apache 2.0 per Prove2Me terms), P2M port 20261213.
Source: prove2me/LL_Gauss_lower_window_high_negative_bottom_gaussian_lower_window_high_small_delta.lean, written against Lean 4.33.1; adapted to the lab pin (Lean 4.35, Mathlib v4.35.0).
The source body is wrapped unchanged in `namespace LeanLab.P2M.G_lower_window_high_small_delta`; the final theorem is `LeanLab.P2M.G_lower_window_high_small_delta.solution`.
AI wrote the port wrapper.
-/
import Mathlib.Analysis.MellinTransform
import LeanLab.P2M.Defs.Def_LL_Gauss_lower_window_high_e
import LeanLab.P2M.Defs.Def_LL_Gauss_lower_window_high_gaussianMellin
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_small_delta

namespace LeanLab.P2M.G_lower_window_high_small_delta

open Real LL_Gauss_lower_window_high

theorem solution (δ : ℝ) (hδ : |δ| ≤ 1)
    {t : ℝ} (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have h1 : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa only [gaussianMellin, e] using
      GaussianMellinBound.small_delta δ hδ (by linarith : -(23 / 16) ≤ t) (by linarith : t ≤ -1)
  linarith [norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))]

end LeanLab.P2M.G_lower_window_high_small_delta
