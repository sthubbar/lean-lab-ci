import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-!
# Split of the conductor eleven Euler Maclaurin comparison

The target compares a remainder upper envelope with the norm of an explicit finite main term.
The split separates the two one-sided numerical estimates at the common bound `1/10`.
The assembly is only transitivity.  The remaining work is a certified finite evaluation on the
closed half box, with the strict upper edge for the real part handled by continuity or monotonicity.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta

/-- LEAF: Uniform remainder estimate.  For every primitive character of conductor eleven and every
point of the half box, the explicit remainder envelope is strictly below `1/10`.  This is the
upper-estimate half of the numerical comparison. -/
theorem em_remainder_bound_level_eleven_F8903 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      (1 : ℝ) / 10 := by
  sorry

/-- LEAF: Uniform main-term lower estimate.  For every primitive character of conductor eleven and
every point of the half box, the norm of the explicit finite Euler Maclaurin main term is strictly
above `1/10`.  This is the lower-estimate half of the numerical comparison. -/
theorem em_main_lower_level_eleven_F8903 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      (1 : ℝ) / 10 <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Assembly of the conductor eleven comparison from the two one-sided numerical estimates. -/
theorem EM_main_beats_level_eleven_F8903 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 11) : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 → ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) < ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) + ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 + s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  intro s hσ0 hσ1 ht0 ht1
  have hrem := em_remainder_bound_level_eleven_F8903 χ hχ hq s hσ0 hσ1 ht0 ht1
  have hmain := em_main_lower_level_eleven_F8903 χ hχ hq s hσ0 hσ1 ht0 ht1
  exact hrem.trans hmain

#eval decide ((5211 : ℚ) / 100000 < 1 / 10)
#eval decide ((1 : ℚ) / 10 < 17479 / 100000)

end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
