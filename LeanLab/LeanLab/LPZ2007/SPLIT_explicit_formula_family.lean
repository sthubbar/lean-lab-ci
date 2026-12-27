import LeanLab.LPZ2007.Decomp106

namespace LeanLab.LPZ2007.Decomp106

open scoped BigOperators
open Real

/-- LEAF. Chooses the positive threshold and supplies the close major arc estimate for the covering family of exceptional moduli under the modulus avoiding condition. -/
theorem leaf_close_estimate (hexp : Lemma41) :
    ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ (Cstar : ℕ) (H T X0 : ℝ), 1 ≤ Cstar ∧ 1 ≤ H ∧ 1 ≤ T ∧
        ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P → ∀ rs : Finset ℕ,
          (∀ z ∈ EZero X H T P, z.1 ∈ rs) →
          ∀ n : ℕ, Even n → InJ X n → (∀ r ∈ rs, ¬ r ∣ Cstar * n) →
            ‖RM X P n - n * sing n‖ ≤ η * n * sing n := by
  sorry

/-- LEAF. Bounds the number of exceptional moduli picked from EZero by one constant and chooses a common threshold for all admissible P. -/
theorem leaf_moduli_family (hcount : JutilaBound)
    (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ (C1 : ℕ) (X1 : ℝ), 0 < X1 ∧
      ∀ X : ℝ, X1 ≤ X → ∀ P : ℝ, PRange X P →
        ∃ rs : Finset ℕ, rs.card ≤ C1 ∧
          (∀ r ∈ rs, ∃ z ∈ EZero X H T P, z.1 = r) ∧
          (∀ z ∈ EZero X H T P, z.1 ∈ rs) := by
  sorry

/-- LEAF. Chooses the major arc parameter P in the range PRange X P for every large X. -/
theorem leaf_prange_choice (hexp : Lemma41) :
    ∃ X1 : ℝ, 0 < X1 ∧ ∀ X : ℝ, X1 ≤ X → ∃ P : ℝ, PRange X P := by
  sorry

/-- LEAF. Gives the uniform major arc norm bound for every even n in J of X and every admissible P. -/
theorem leaf_uniform_bound (hexp : Lemma41) :
    ∃ (B X2 : ℝ), 0 < B ∧ ∀ X : ℝ, X2 ≤ X → ∀ P : ℝ, PRange X P →
      ∀ n : ℕ, Even n → InJ X n → ‖RM X P n‖ ≤ B * n * sing n := by
  sorry

theorem explicit_formula_family_split (hexp : Lemma41) (hcount : JutilaBound) :
    ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ (Cstar C1 : ℕ) (B H T X0 : ℝ), 1 ≤ Cstar ∧ 1 ≤ H ∧ 1 ≤ T ∧
        ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧
          ∃ rs : Finset ℕ, rs.card ≤ C1 ∧
            (∀ r ∈ rs, ∃ z ∈ EZero X H T P, z.1 = r) ∧
            (∀ n : ℕ, Even n → InJ X n → (∀ r ∈ rs, ¬ r ∣ Cstar * n) →
              ‖RM X P n - n * sing n‖ ≤ η * n * sing n) ∧
            (∀ n : ℕ, Even n → InJ X n → ‖RM X P n‖ ≤ B * n * sing n) := by
  obtain ⟨Xp, hXp, hPRange⟩ := leaf_prange_choice hexp
  obtain ⟨η0, hη0, hclose⟩ := leaf_close_estimate hexp
  obtain ⟨B, Xu, hBu, hunif⟩ := leaf_uniform_bound hexp
  refine ⟨η0, hη0, ?_⟩
  intro η hη hηsmall
  obtain ⟨Cstar, H, T, Xc, hCstar, hH, hT, hcloseη⟩ := hclose η hη hηsmall
  obtain ⟨C1, Xm, hXm, hmod⟩ := leaf_moduli_family hcount H T hH hT
  refine ⟨Cstar, C1, B, H, T, max Xc (max Xp (max Xm Xu)), hCstar, hH, hT, ?_⟩
  intro X hX
  have hXc : Xc ≤ X := le_trans (le_max_left _ _) hX
  have hXp' : Xp ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXm' : Xm ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hXu' : Xu ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  obtain ⟨P, hP⟩ := hPRange X hXp'
  obtain ⟨rs, hcard, hsource, hcover⟩ := hmod X hXm' P hP
  refine ⟨P, hP, rs, hcard, hsource, ?_, ?_⟩
  · intro n hn hinj hdiv
    exact hcloseη X hXc P hP rs hcover n hn hinj hdiv
  · intro n hn hinj
    exact hunif X hXu' P hP n hn hinj

end LeanLab.LPZ2007.Decomp106

#print axioms LeanLab.LPZ2007.Decomp106.explicit_formula_family_split
