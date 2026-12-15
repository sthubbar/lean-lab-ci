/-
Ported from Prove2Me (accepted proof, Apache 2.0 per Prove2Me terms), P2M port 20261213.
Source: prove2me/LL_Gauss_lower_window_mid_negative_bottom_gaussian_lower_window_mid_center.lean, written against Lean 4.33.1; adapted to the lab pin (Lean 4.35, Mathlib v4.35.0).
The source body is wrapped unchanged in `namespace LeanLab.P2M.G_lower_window_mid_center`; the final theorem is `LeanLab.P2M.G_lower_window_mid_center.solution`.
AI wrote the port wrapper.
-/
import Mathlib.Analysis.MellinTransform
import LeanLab.P2M.Defs.Def_LL_Gauss_lower_window_mid_e
import LeanLab.P2M.Defs.Def_LL_Gauss_lower_window_mid_gaussianMellin
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_small_delta
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_large_delta

namespace LeanLab.P2M.G_lower_window_mid_center

open Real LL_Gauss_lower_window_mid

theorem solution (δ : ℝ) {t : ℝ}
    (hlo : -(17 / 12) ≤ t) (hhi : t ≤ -(67 / 48)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hlo' : -(23 / 16) ≤ t := by linarith
  have hhi' : t ≤ -1 := by linarith
  rcases le_total |δ| 1 with hδ | hδ
  · have h1 : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      simpa only [gaussianMellin, e] using GaussianMellinBound.small_delta δ hδ hlo' hhi'
    linarith [norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))]
  · have h1 : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      simpa only [gaussianMellin, e] using GaussianMellinBound.large_delta δ hδ hlo' hhi'
    linarith [norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))]

end LeanLab.P2M.G_lower_window_mid_center
