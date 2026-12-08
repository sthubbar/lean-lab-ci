import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_level_one_near_threshold_low

/-!
# Split of the near-height zero count estimate

The source is Trudgian 2014, display (1.2), combined with display (2.5).  For
`0 ≤ T ≤ 5.45 * 10 ^ 8`, the sign sum of the zeros of zeta satisfies
`|S T| ≤ 2.31366`.  The Riemann von Mangoldt formula turns this into the two one-sided
estimates for the zero count.  The `0.2 / T` term comes from the remainder in display (2.5).

This file isolates those two one-sided estimates.  The assembly is algebraic and has no
admitted proof.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF: The upper side of the zero-count estimate.  This step bounds the count minus its
main term from above by the constant `2.31366` and the remainder `0.2 / T`. -/
theorem trudgian2014_count_near_upper_F6546 (T : ℝ) (hTe : Real.exp 1 ≤ T)
    (hT : T ≤ 5.45e8) :
    bookCount (1 : DirichletCharacter ℂ 1) T
        - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8
      ≤ 2.31366 + 0.2 / T := by
  have h : |bookCount (1 : DirichletCharacter ℂ 1) T
      - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8|
    ≤ 2.31366 + 0.2 / T := by
    exact trudgian2014_count_near_cited T hTe hT
  -- From |a| ≤ b deduce a ≤ b (the right conjunct of abs_le).
  exact (abs_le.mp h).2

/-- LEAF: The lower side of the zero-count estimate.  This step bounds the main term minus
the count from above by the constant `2.31366` and the remainder `0.2 / T`. -/
theorem trudgian2014_count_near_lower_F6546 (T : ℝ) (hTe : Real.exp 1 ≤ T)
    (hT : T ≤ 5.45e8) :
    -(2.31366 + 0.2 / T)
      ≤ bookCount (1 : DirichletCharacter ℂ 1) T
        - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8 := by
  have h : |bookCount (1 : DirichletCharacter ℂ 1) T
      - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8|
    ≤ 2.31366 + 0.2 / T := by
    exact trudgian2014_count_near_cited T hTe hT
  -- From |a| ≤ b deduce -b ≤ a (the left conjunct of abs_le).
  exact (abs_le.mp h).1

/-- Assembly of the two one-sided estimates into the absolute-value estimate. -/
theorem trudgian2014_count_near_cited_F6546 (T : ℝ) (hTe : Real.exp 1 ≤ T) (hT : T ≤ 5.45e8) :
    |bookCount (1 : DirichletCharacter ℂ 1) T
        - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8|
      ≤ 2.31366 + 0.2 / T := by
  apply abs_le.mpr
  exact ⟨trudgian2014_count_near_lower_F6546 T hTe hT,
    trudgian2014_count_near_upper_F6546 T hTe hT⟩

end LeanLab.HelfgottMajor.ZeroCount1623
