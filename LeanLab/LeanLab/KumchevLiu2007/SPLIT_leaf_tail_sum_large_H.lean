import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_by_range

/-
Split of the large-window tail estimate into its norm-square expansion, its diagonal
contribution and its ordered off-diagonal contribution.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Expand the integrated squared norm of the fixed tail into its diagonal sum and
its ordered off-diagonal sum; this is the algebraic step that separates the two estimates. -/
theorem leaf_tail_sum_large_H_expand (Y z α a b : ℝ) :
    (∫ t in a..b,
      ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
        roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
    (∫ t in a..b,
      ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
        ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
    (∫ t in a..b,
      ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
        ∑ n ∈ ((squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2)).erase m,
          ((roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) *
            (starRingEnd ℂ)
              (roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))).re) := by
  sorry

/-- LEAF: Bound the diagonal contribution to the fixed-tail mean square by the square of
the full window with the requested logarithmic saving; this isolates the non-cancellation part. -/
theorem leaf_tail_sum_large_H_diagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * windowY X ε ^ 2 / Real.log X ^ A := by
  sorry

/-- LEAF: Bound the ordered off-diagonal contribution to the fixed-tail mean square by
the square of the full window with the requested logarithmic saving; this isolates the
phase-cancellation estimate between distinct indices. -/
theorem leaf_tail_sum_large_H_off_diagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ∑ n ∈ ((squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2)).erase m,
              ((roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) *
                (starRingEnd ℂ)
                  (roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))).re) ≤
            C * windowY X ε ^ 2 / Real.log X ^ A := by
  sorry

/-- Assembly of the fixed-tail mean square from its diagonal and off-diagonal bounds. -/
theorem leaf_tail_sum_large_H_split (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) → windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B → |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ → ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) → (∫ t in (windowY X ε / 4)..(windowY X ε / 2), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * windowY X ε ^ 2 / Real.log X ^ A := by
  obtain ⟨Bd, hBd, hd⟩ := leaf_tail_sum_large_H_diagonal A hA
  obtain ⟨Bo, hBo, ho⟩ := leaf_tail_sum_large_H_off_diagonal A hA
  refine ⟨max Bd Bo, lt_max_of_lt_right hBo, fun B hB ε hε => ?_⟩
  have hBdB : Bd ≤ B := (le_max_left _ _).trans hB
  have hBoB : Bo ≤ B := (le_max_right _ _).trans hB
  obtain ⟨Cd, Xd, hCd, hXd, hd'⟩ := hd B hBdB ε hε
  obtain ⟨Co, Xo, hCo, hXo, ho'⟩ := ho B hBoB ε hε
  refine ⟨Cd + Co, max Xd Xo, by positivity, hXd.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU hYH hHi α q a hcop hqP hqQ hclose z hz hzY
  have hXdX : Xd ≤ X := (le_max_left _ _).trans hX
  have hXoX : Xo ≤ X := (le_max_right _ _).trans hX
  have ed := hd' X H hXdX hH hHU hYH hHi α q a hcop hqP hqQ hclose z hz hzY
  have eo := ho' X H hXoX hH hHU hYH hHi α q a hcop hqP hqQ hclose z hz hzY
  calc
    (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ∑ n ∈ ((squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2)).erase m,
              ((roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) *
                (starRingEnd ℂ)
                  (roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))).re) :=
      leaf_tail_sum_large_H_expand (windowY X ε) z α (windowY X ε / 4) (windowY X ε / 2)
    _ ≤ Cd * windowY X ε ^ 2 / Real.log X ^ A +
        Co * windowY X ε ^ 2 / Real.log X ^ A := add_le_add ed eo
    _ = (Cd + Co) * windowY X ε ^ 2 / Real.log X ^ A := by ring

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit
