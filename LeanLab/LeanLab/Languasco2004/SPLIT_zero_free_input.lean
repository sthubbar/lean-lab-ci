/-
Split of the zero-free region input `zero_free_input` from
`LeanLab.Languasco2004.Decomp489a` into its principal-character and
nonprincipal-character cases, further separating nonreal from real zeros.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Languasco2004.Decomp489a

namespace LeanLab.Languasco2004.Decomp489a
open Finset Real MeasureTheory Decomp279b
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: principal-character step of the zero-free region, excluding only
the pole point at `s = 1` and reducing the principal character to the zeta
zero-free estimate away from that point. -/
theorem principal_character_zero_free :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
      ∀ s : ℂ, s ≠ 1 →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s ≠ 0 := by
  sorry

/-- LEAF: nonprincipal nonreal-zero step of the zero-free region, giving the
uniform zero-free estimate for characters different from the principal one
at zeros with nonzero imaginary part. -/
theorem nonprincipal_nonreal_zero_free :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, s.im ≠ 0 →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
  sorry

/-- LEAF: nonprincipal real-zero step of the zero-free region, covering all
real zeros of characters different from the principal one, including the
exceptional real zero bound and the point `s = 1`. -/
theorem nonprincipal_real_zero_free :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, s.im = 0 →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
  sorry

/-- Assembly of the zero-free region from the principal-character and
nonprincipal-character leaves, splitting on the character and on whether
the zero is real. -/
theorem zero_free_input_split : CharacterZeroFreeRegion := by
  intro ε hε
  obtain ⟨c1, hc1pos, h1⟩ := principal_character_zero_free ε hε
  obtain ⟨c2, hc2pos, h2⟩ := nonprincipal_nonreal_zero_free ε hε
  obtain ⟨c3, hc3pos, h3⟩ := nonprincipal_real_zero_free ε hε
  refine ⟨min c1 (min c2 c3), lt_min hc1pos (lt_min hc2pos hc3pos), ?_⟩
  intro q hq χ s hns hre
  let d : ℝ := max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ))
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpow : (0 : ℝ) < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hqpos ε
  have hdnn : 0 ≤ d := le_trans hqpow.le (le_max_left _ _)
  have hreg : ∀ ci : ℝ, min c1 (min c2 c3) ≤ ci →
      1 - ci / d < s.re := by
    intro ci hci
    have hdiv : min c1 (min c2 c3) / d ≤ ci / d :=
      div_le_div_of_nonneg_right hci hdnn
    have hre' : 1 - min c1 (min c2 c3) / d < s.re := by simpa [d] using hre
    linarith
  by_cases hχ : χ = 1
  · have hs1 : s ≠ 1 := by
      rcases hns with h | h
      · exact absurd hχ h
      · exact h
    have hreg1 := hreg c1 (min_le_left _ _)
    rw [hχ]
    exact h1 q hq s hs1 hreg1
  · by_cases him : s.im = 0
    · exact h3 q hq χ hχ s him
        (hreg c3 (le_trans (min_le_right _ _) (min_le_right _ _)))
    · exact h2 q hq χ hχ s him
        (hreg c2 (le_trans (min_le_right _ _) (min_le_left _ _)))

end
end LeanLab.Languasco2004.Decomp489a
