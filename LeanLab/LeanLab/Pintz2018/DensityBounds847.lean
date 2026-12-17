import Lean

/-!
# Algebra of the two Pintz zero-count bounds on page 33

The applications are conditional on the cited analytic square estimates.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.DensityBounds847

open Lean.Grind in
/-- Display 7.22, conditional on the square estimate of display 7.21. -/
theorem theoremH_count_of_721 {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (N Δ ξ ε : R) (hN : 0 ≤ N) (hξ : ξ ≤ 1) (hden : 0 < Δ ^ 2 - ξ - ε)
    (hs : (N * Δ) ^ 2 ≤ N + ξ * (N ^ 2 - N) + ε * N ^ 2) :
    N ≤ (1 - ξ) / (Δ ^ 2 - ξ - ε) := by
  rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hden]
  by_cases h0 : N = 0
  · subst N
    rw [Semiring.zero_mul]
    grind
  · have hpos : 0 < N := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
    grind

open Lean.Grind in
/-- Display 7.24, conditional on the square estimate of display 7.23. -/
theorem theoremI_count_of_723 {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (N Δ ε : R) (hN : 0 ≤ N) (hden : 0 < Δ ^ 2 - ε)
    (hs : (N * Δ) ^ 2 ≤ N + ε * N ^ 2) :
    N ≤ 1 / (Δ ^ 2 - ε) := by
  have sub_zero (x : R) : x - 0 = x := by grind
  have hden' : 0 < Δ ^ 2 - 0 - ε := by simpa only [sub_zero] using hden
  have hs' : (N * Δ) ^ 2 ≤ N + 0 * (N ^ 2 - N) + ε * N ^ 2 := by
    simpa only [Semiring.zero_mul, Semiring.add_zero] using hs
  simpa only [sub_zero] using
    theoremH_count_of_721 N Δ 0 ε hN (Std.le_of_lt OrderedRing.zero_lt_one) hden' hs'

end LeanLab.Pintz2018.DensityBounds847
