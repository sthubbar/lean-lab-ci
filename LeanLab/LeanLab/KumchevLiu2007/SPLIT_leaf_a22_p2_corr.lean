import LeanLab.KumchevLiu2007.SPLIT_S3_major_arc_rough_correction_F2981

namespace LeanLab.KumchevLiu2007.F2981.S3RoughCorr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open LeanLab.KumchevLiu2007.Prep1121KLMajor LeanLab.KumchevLiu2007.Split1122KLA22Parts
open scoped BigOperators Topology

/-- LEAF: Bound the integrated square of the semiprime character defect for the principal
character, the case carrying the discrete model subtraction. -/
theorem leaf_a22_p2_corr_principal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖p2SqDefect (1 : DirichletCharacter ℂ q) (windowY X ε)
              (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- For a nonprincipal character the semiprime defect has no model term: it is the bare
character sum over the products p1 p2 with z0 ≤ p1 ≤ p2 in the short square window. -/
theorem p2SqDefect_of_ne_one_t11871 {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (Y P δ t : ℝ) :
    p2SqDefect χ Y P δ t =
      ∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
        (if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
            p1 ≤ p2 ∧ m = p1 * p2 then χ m else 0) := by
  unfold p2SqDefect
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [if_neg hχ, sub_zero]

/-- LEAF: Bound the integrated square of the semiprime character defect for every
nonprincipal character, where the principal-model subtraction is absent. -/
theorem leaf_a22_p2_corr_nonprincipal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖p2SqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  suffices h : ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
            (if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                p1 ≤ p2 ∧ m = p1 * p2 then χ m else 0)‖ ^ 2) ≤
          C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) by
    obtain ⟨C, X0, hC, hmain⟩ := h
    refine ⟨C, X0, hC, fun X H hX hHl hHu q hq hqP χ hχ δ hδ hδu => ?_⟩
    simp_rw [p2SqDefect_of_ne_one_t11871 χ hχ]
    exact hmain X H hX hHl hHu q hq hqP χ hχ δ hδ hδu
  -- Analytic core: short interval mean square of χ over products p1 p2, the Huxley type
  -- input of P0088 page 15; absent from Mathlib.
  sorry

/-- The semiprime correction follows by separating the principal character from all
other characters and adding the two case constants. -/
theorem leaf_a22_p2_corr_split : A22P2Corr := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_a22_p2_corr_principal B hB ε hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_a22_p2_corr_nonprincipal B hB ε hε hε'
  refine ⟨C1 + C2, max (max X1 X2) 1, by positivity, ?_⟩
  intro X H hX hHl hHu q hq hqP χ δ hδ hδu
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXone : 1 ≤ X := (le_max_right _ _).trans hX
  have hK : 0 ≤ ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
      (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _)
      (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hXone) _) _)
  by_cases hχ : χ = 1
  · subst χ
    have hbound := h1 X H hx1 hHl hHu q hq hqP δ hδ hδu
    nlinarith [mul_nonneg hC2.le hK]
  · have hbound := h2 X H hx2 hHl hHu q hq hqP χ hχ δ hδ hδu
    nlinarith [mul_nonneg hC1.le hK]

end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_p2_corr_split
