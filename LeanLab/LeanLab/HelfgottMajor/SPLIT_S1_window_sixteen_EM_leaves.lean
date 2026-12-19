import LeanLab.HelfgottMajor.SPLIT_S1_window_sixteen

/-!
# Leaves for `LEAF_EM_main_beats_window_sixteen_S1`

Repair of branch `free-nv-7/task10384`: the two `sorry` steps that branch added to the existing
file `SPLIT_S1_window_sixteen_EM.lean` are moved here as separate LEAF theorems, and the parent
theorem is proved from them. Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4,
Section 4.6 page 56, Platt's verification [Pla11], conductor `16`, right half of the window
`1 < Im s <= 2 pi e / 16`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex

variable {q : ℕ} [NeZero q]

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
conductor `16`, right half of the window `1 < Im s ≤ 2πe/16`: the Euler Maclaurin remainder
side is at most `571/10000` on the window. -/
theorem leaf_EM_remainder_le_window_sixteen_S1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤
      (571 : ℝ) / 10000 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
conductor `16`, right half of the window `1 < Im s ≤ 2πe/16`: certified complex interval
evaluation of the Euler Maclaurin main term with `N = 3` over the four primitive characters
mod `16` gives it strictly above `571/10000`. -/
theorem leaf_EM_main_gt_window_sixteen_S1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (571 : ℝ) / 10000 < ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

end LeanLab.HelfgottMajor.ZeroCount1623
