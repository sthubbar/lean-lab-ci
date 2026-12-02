import LeanLab.HelfgottMajor.BookTailMidThree757
import LeanLab.HelfgottMajor.BookTailMidOne757
import LeanLab.HelfgottMajor.BookTailOuter757
import LeanLab.HelfgottMajor.BookTailConductor757

/-!
The exact scalar conclusions behind Helfgott Major arcs page 41 Lemma 4.5,
using the corrected envelope and decay rates from book Part IV pages 437 to 439.
AI wrote the Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

/-- The exact corrected scalar comparison for every conductor at least three. -/
theorem large_scalar_certified : type_of% @S16LargeNumeric.large_scalar := by
  apply large_scalar_iff_conductor_three.mpr
  intro δ T hδ hT
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hB := (le_max_left _ _).trans (book_tail_boundary_error_le 3 hT100)
  by_cases hlow : T ≤ (π * δ) ^ 2
  · exact large_scalar_of_outer_ratio 3 δ T _ hδ hT (Or.inl hlow) hB
  by_cases hhigh : 2 * (π * δ) ^ 2 ≤ T
  · exact large_scalar_of_outer_ratio 3 δ T _ hδ hT (Or.inr hhigh) hB
  exact book_tail_scalar_mid_three δ T hδ hT
    ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (le_of_not_ge hhigh))

/-- The exact corrected scalar comparison for the trivial character. -/
theorem large_scalar_zeta_certified : type_of% @S16LargeNumeric.large_scalar_zeta := by
  intro δ T hδ hT
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hB' := (le_max_right _ _).trans (book_tail_boundary_error_le 1 hT100)
  have hB : 2 * (0.17 * log T + 2) ≤ 4.2 * log (((1 : ℕ) : ℝ) * T / (2 * π)) := by
    simpa only [Nat.cast_one, one_mul] using hB'
  by_cases hlow : T ≤ (π * δ) ^ 2
  · exact large_scalar_of_outer_ratio 1 δ T _ hδ hT (Or.inl hlow) hB
  by_cases hhigh : 2 * (π * δ) ^ 2 ≤ T
  · exact large_scalar_of_outer_ratio 1 δ T _ hδ hT (Or.inr hhigh) hB
  exact book_tail_scalar_mid_one δ T hδ hT
    ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (le_of_not_ge hhigh))

end LeanLab.HelfgottMajor.BookTail757
