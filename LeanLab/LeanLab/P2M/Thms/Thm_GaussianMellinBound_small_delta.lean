/-
Pulled from Prove2Me 2026-11-24, theorem GaussianMellinBound.small_delta, id 843b0516-3faa-4d2d-8a9d-d9802681cda0, accepted submission 9bb2ae34-6adb-4235-88f6-70a540eba130 by kmehltretter82, accepted 2026-11-24. https://beta.prove2.me . Apache 2.0 per Prove2Me terms. Their environment: Lean v4.33.1 unless noted; not yet ported to the lab's Lean 4.35 and not built here.
-/
import Mathlib.Analysis.MellinTransform
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_small_delta_p1
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_small_delta_p2
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_small_delta_p3
import LeanLab.P2M.Thms.Thm_GaussianMellinBound_small_delta_p4

open Real

theorem GaussianMellinBound.small_delta (δ : ℝ) (hδ : |δ| ≤ 1) {t : ℝ}
    (hlo : -(23 / 16) ≤ t) (hhi : t ≤ -1) :
    ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))
      ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))
        ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hd := abs_le.mp hδ
  rcases le_total δ (-(3 / 4)) with h1 | h1
  · exact P2MP1.GaussianMellinBound.small_delta_p1 δ hd.1 h1 hlo hhi
  · rcases le_total δ (-(1 / 2)) with h2 | h2
    · exact P2MP2.GaussianMellinBound.small_delta_p2 δ h1 h2 hlo hhi
    · rcases le_total δ 0 with h3 | h3
      · exact P2MP3.GaussianMellinBound.small_delta_p3 δ h2 h3 hlo hhi
      · exact P2MP4.GaussianMellinBound.small_delta_p4 δ h3 hd.2 hlo hhi
