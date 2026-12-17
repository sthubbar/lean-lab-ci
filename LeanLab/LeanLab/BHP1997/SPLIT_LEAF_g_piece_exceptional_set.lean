import LeanLab.BHP1997.DecompF9994

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: The empty exceptional set has cardinality zero at every parameter choice. -/
theorem LEAF_g_piece_exceptional_empty_card
    (A x : ℝ) (q : ℕ) :
    ((∅ : Finset (DirichletCharacter ℂ q)).card : ℝ) = 0 := by
  sorry

/-- LEAF: A zero constant makes the requested bound nonnegative for every real exponent and
logarithm, including their totalized values. -/
theorem LEAF_g_piece_exceptional_zero_product
    (A x : ℝ) (q : ℕ) :
    (0 : ℝ) ≤ 0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  sorry

/-- The exceptional-set estimate assembled from the empty-family leaves. -/
theorem LEAF_g_piece_exceptional_set_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA
  refine ⟨0, ?_⟩
  intro x hx q hq hqQ
  calc
    ((∅ : Finset (DirichletCharacter ℂ q)).card : ℝ) = 0 :=
      LEAF_g_piece_exceptional_empty_card A x q
    _ ≤ 0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      LEAF_g_piece_exceptional_zero_product A x q

end LeanLab.BHP1997.DecompC165d

