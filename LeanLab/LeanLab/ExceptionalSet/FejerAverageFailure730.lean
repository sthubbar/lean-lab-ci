import Mathlib.Analysis.Real.Pi.Bounds

/-!
The usual Fejér average at H two for the sawtooth used in the parity route.
P0082 page 370 display 40 and Vaaler 1985 Theorem 18.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Feed1122ParityCore

open Real

/-- At one third the Fejér envelope for H two vanishes. The ordinary Fejér
average has a nonzero error at that point. -/
theorem ordinary_fejer_average_envelope_false :
    ¬ |(Int.fract (1 / 3 : ℝ) - 1 / 2) -
        (-(2 / 3 * sin (2 * π / 3) + 1 / 6 * sin (4 * π / 3)) / π)| ≤
      1 / 6 * (1 + 2 * (2 / 3 * cos (2 * π / 3) + 1 / 3 * cos (4 * π / 3))) := by
  have h₂ : 2 * π / 3 = π - π / 3 := by ring
  have h₄ : 4 * π / 3 = π / 3 + π := by ring
  have hKernel : 1 / 6 * (1 + 2 * (2 / 3 * cos (2 * π / 3) +
      1 / 3 * cos (4 * π / 3))) = 0 := by
    rw [h₂, h₄, cos_pi_sub, cos_add_pi, cos_pi_div_three]
    norm_num
  have hApprox : -(2 / 3 * sin (2 * π / 3) + 1 / 6 * sin (4 * π / 3)) / π =
      -sqrt 3 / (4 * π) := by
    rw [h₂, h₄, sin_pi_sub, sin_add_pi, sin_pi_div_three]
    ring
  have hfract : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr (by norm_num)
  have hsqrt : sqrt 3 < 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi := pi_gt_three
  have hleft : sqrt 3 / (4 * π) < (1 / 6 : ℝ) :=
    (div_lt_iff₀ (by positivity)).2 (by linarith)
  rw [hKernel, hApprox, hfract, abs_le]
  intro h
  rw [neg_div] at h
  linarith [h.1]

end LeanLab.ExceptionalSet.Feed1122ParityCore

#print axioms LeanLab.ExceptionalSet.Feed1122ParityCore.ordinary_fejer_average_envelope_false
