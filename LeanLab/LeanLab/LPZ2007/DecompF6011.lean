import Mathlib
import LeanLab.LPZ2007.Statements
import LeanLab.LPZ2007.Eq3Reduce
import LeanLab.LPZ2007.RgUpperProof

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

/-- LEAF The prime-pair counting function has the uniform upper bound needed to control the exponents omitted from the short exponent range. -/
theorem leaf_rgUpper_F6011 : Eq3Reduce.RgUpper := by
  exact RgUpperProof.rgUpper

/-- LEAF The omitted exponent tuples contribute at most the required logarithmic error. -/
theorem leaf_tail_F6011 : Eq3Reduce.TailBound := by
  exact Eq3Reduce.tail_of_rgUpper leaf_rgUpper_F6011

/-- LEAF The major-arc and minor-arc integrals together equal the Fourier count over the short exponent range. -/
theorem leaf_split_F6011 (k : ℕ) {X P : ℝ} (hP : 0 < P)
    (hPX : P * (P + 1) ≤ X) (N : ℕ) :
    RMpp k X P N + Rmpp k X P N = (Eq3Reduce.Rpp' k X N : ℂ) := by
  exact Eq3Reduce.split_identity k hP hPX N

/-- The decomposition of the prime-power weighted sum on the major and minor arcs, with the logarithmic error from the omitted exponent tuples. -/
theorem eq3_F6011 : Eq3 := by
  intro k hk
  obtain ⟨B, X0, hB⟩ := leaf_tail_F6011 k hk
  refine ⟨B, max X0 64, fun X hX P hP N hN hJ => ?_⟩
  obtain ⟨hP0, hPX⟩ :=
    Eq3Reduce.prange_ok (le_trans (le_max_right _ _) hX) hP
  rw [leaf_split_F6011 k hP0 hPX N, Complex.ofReal_re]
  exact hB X (le_trans (le_max_left _ _) hX) N hN hJ

end

end LeanLab.LPZ2007
