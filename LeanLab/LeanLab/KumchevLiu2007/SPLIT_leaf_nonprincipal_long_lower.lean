import LeanLab.KumchevLiu2007.SPLIT_semiprime_long_dyadic

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: Expand the squared norm of the character-twisted finite window sum into its
diagonal and strictly off-diagonal contributions. The two window indicators are integrated
over the lower dyadic interval, giving the algebraic first step of the mean-square estimate. -/
theorem leaf_nonprincipal_long_lower_norm_sq_expansion (Y u : ℝ) (c : ℕ → ℂ) :
    (∫ t in Y / 4..Y / 2, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 4..Y / 2,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 4..Y / 2,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  sorry

/-- LEAF: Bound the diagonal contribution to the expanded character-twisted second moment.
Each term contains only one coefficient and one integrated window indicator, isolating the
non-cancellation part of the lower dyadic estimate. -/
theorem leaf_nonprincipal_long_lower_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2 *
          (∫ t in windowY X ε / 4..windowY X ε / 2,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF: Bound the strictly off-diagonal correlation sum in the expanded character-twisted
second moment. This isolates the cancellation between distinct coefficients after the
elementary diagonal contribution has been removed. -/
theorem leaf_nonprincipal_long_lower_off_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
            ((blockSquareSemiprimeWeight X B ε m * χ m) *
              (starRingEnd ℂ) (blockSquareSemiprimeWeight X B ε n * χ n)).re *
            (∫ t in windowY X ε / 4..windowY X ε / 2,
              (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
              (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- The lower dyadic character-twisted estimate from its diagonal and off-diagonal parts. -/
theorem leaf_nonprincipal_long_lower_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 4..windowY X ε / 2, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_nonprincipal_long_lower_diagonal B ε hB hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_nonprincipal_long_lower_off_diagonal B ε hB hε hε'
  refine ⟨Cd + Co, max Xd Xo, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  rw [leaf_nonprincipal_long_lower_norm_sq_expansion]
  have hdiag := hd X ((le_max_left _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hoff := ho X ((le_max_right _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  calc
    _ ≤ Cd * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) +
        Co * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := add_le_add hdiag hoff
    _ = (Cd + Co) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic
