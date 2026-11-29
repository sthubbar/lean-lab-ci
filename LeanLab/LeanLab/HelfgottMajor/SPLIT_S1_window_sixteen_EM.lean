import LeanLab.HelfgottMajor.SPLIT_S1_window_sixteen
import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-!
# Split of `LEAF_rightHalf_window_sixteen_S1`, burst 20261129 S1, step F3164-window-split-p2

The leaf `LEAF_rightHalf_window_sixteen_S1` of `SPLIT_S1_window_sixteen` asks that a primitive
`L(s, χ)` mod `16` have no zero with `1/2 ≤ Re ρ < 1`, `1 < Im ρ ≤ 2πe/16`. As for the box
`0 < Im ρ ≤ 1` in `Feed1127LowZeroEMHalf`, at this height the Euler Maclaurin formula with two
Bernoulli terms separates `L` from `0`.

* LEAF HARD `LEAF_EM_main_beats_window_sixteen_S1`: with `N = 3`, the Euler Maclaurin main term
  beats the remainder bound of `Feed1127LowZeroEMHalf.LFunction_EM2_bound` on the window, an
  inequality between explicit finite sums of complex powers of rationals, the certified
  evaluation form of Platt's verification [Pla11] cited at P0014 Section 4.6 page 56.
  Numerically TRUE: smallest margin `0.53` on a 51 by 41 grid, character `χ(-1) = -1`,
  `χ(5) = -i`, near `0.6 + 1.0675 i`.
* PROVED `LEAF_rightHalf_window_sixteen_S1_of`: the parent statement, character for character,
  from that leaf and `Feed1127LowZeroEMHalf.LFunction_EM2_bound`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex

variable {q : ℕ} [NeZero q]

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
conductor `16`, right half of the window `1 < Im s ≤ 2πe/16`, in the explicit form of a
certified evaluation: the Euler Maclaurin main term with `N = 3` beats the remainder bound of
`Feed1127LowZeroEMHalf.LFunction_EM2_bound`. mpmath margin at least `0.53`. HARD. -/
theorem LEAF_EM_main_beats_window_sixteen_S1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Assembly, burst 20261129 S1 F3164-window-split-p2: the statement of
`LEAF_rightHalf_window_sixteen_S1` character for character. At a zero `ρ` in the window the
left side of `Feed1127LowZeroEMHalf.LFunction_EM2_bound` with `N = 3` is the norm of the main
term, which `LEAF_EM_main_beats_window_sixteen_S1` puts strictly above the same bound. -/
theorem LEAF_rightHalf_window_sixteen_S1_of (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 1 < ρ.im →
      2 * Real.pi * Real.exp 1 / (q : ℝ) < ρ.im := by
  intro ρ hL h0 h1 ht
  by_contra hle
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    norm_num at h1
  have hA := Feed1127LowZeroEMHalf.LFunction_EM2_bound χ (by linarith) hρ1 3
  rw [hL, zero_sub, norm_neg] at hA
  have hB := LEAF_EM_main_beats_window_sixteen_S1 χ hχ hq ρ h0 h1 ht (not_lt.mp hle)
  exact lt_irrefl _ (lt_of_le_of_lt hA hB)

example : type_of% @LEAF_rightHalf_window_sixteen_S1_of =
    type_of% @LEAF_rightHalf_window_sixteen_S1 := rfl

end LeanLab.HelfgottMajor.ZeroCount1623
