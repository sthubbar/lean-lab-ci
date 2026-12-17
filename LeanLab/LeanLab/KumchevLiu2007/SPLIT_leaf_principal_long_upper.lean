import LeanLab.KumchevLiu2007.SPLIT_semiprime_long_dyadic
import LeanLab.KumchevLiu2007.SquareWindowDiagonal857

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: Expand the squared norm of a finite window sum into its diagonal and its
strictly off-diagonal contributions, with the two window indicators integrated over the
upper dyadic interval. This is the algebraic first step in the mean-square estimate. -/
theorem leaf_principal_long_upper_norm_sq_expansion (Y u : ℝ) (c : ℕ → ℂ) :
    (∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 2..Y,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 2..Y,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  exact square_window_energy_diagonal_split Y u (Y / 2) (Y) c (by intro hY; linarith)

/-- LEAF: Bound the diagonal contribution to the expanded second moment. Each such term
carries only one coefficient, so the finite window cardinality and the coefficient bound
make this part smaller than the required long-window estimate for all large X. -/
theorem leaf_principal_long_upper_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ‖blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)‖ ^ 2 *
          (∫ t in windowY X ε / 2..windowY X ε,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X₀, hC, hDiag⟩ := short_square_diagonal_block B ε 5 hε (by norm_num)
  refine ⟨C, max 3 X₀, hC, ?_⟩
  intro X hX W hW₁ hW₂ u hu₁ hu₂
  have hX1 : 1 < X := by linarith [le_max_left (3 : ℝ) X₀ |>.trans hX]
  let Y := windowY X ε
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hW : 0 ≤ W := (Real.rpow_nonneg hY _).trans hW₁
  have hu : 0 ≤ u :=
    (mul_nonneg hW (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1.le) _) _)).trans hu₁
  refine hDiag X ((le_max_right _ _).trans hX) W hW₁ u hu hu₂ (Y / 2) Y (by linarith)
    (fun m => blockSquareSemiprimeWeight X B ε m -
      ((∑ p ∈ (Finset.range (m + 1)).filter
        (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
        1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) ?_
  intro m _
  have h₁ : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
    unfold blockSquareSemiprimeWeight
    split_ifs <;> simp
  have h₂ := square_discrete_model_le_four (Task506b.z0 X B ε) m
  have h := norm_sub_le (blockSquareSemiprimeWeight X B ε m)
    ((∑ p ∈ (Finset.range (m + 1)).filter
      (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
      1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  change _ ≤ (5 : ℝ)
  exact h.trans (by linarith)

/-- LEAF: Bound the strictly off-diagonal correlation sum in the expanded second moment.
This isolates the cancellation between distinct coefficients after the elementary diagonal
part has been removed. -/
theorem leaf_principal_long_upper_off_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
            ((blockSquareSemiprimeWeight X B ε m -
              ((∑ p ∈ (Finset.range (m + 1)).filter
                  (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                  1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) *
              (starRingEnd ℂ) (blockSquareSemiprimeWeight X B ε n -
              ((∑ p ∈ (Finset.range (n + 1)).filter
                  (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ n),
                  1 / ((p : ℝ) * Real.log ((n : ℝ) / p)) : ℝ) : ℂ))).re *
            (∫ t in windowY X ε / 2..windowY X ε,
              (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
              (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- The upper dyadic long-window estimate from its diagonal and off-diagonal parts. -/
theorem leaf_principal_long_upper_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          (blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ))‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_principal_long_upper_diagonal B ε hB hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_principal_long_upper_off_diagonal B ε hB hε hε'
  refine ⟨Cd + Co, max Xd Xo, by positivity, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  rw [leaf_principal_long_upper_norm_sq_expansion]
  have hdiag := hd X ((le_max_left _ _).trans hX) W hW1 hW2 u hu1 hu2
  have hoff := ho X ((le_max_right _ _).trans hX) W hW1 hW2 u hu1 hu2
  calc
    _ ≤ Cd * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) +
        Co * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := add_le_add hdiag hoff
    _ = (Cd + Co) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic
