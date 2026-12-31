/-
P0088 page 15, the two long window semiprime leaves split over the two dyadic ranges of t,
from Y / 4 to Y / 2 and from Y / 2 to Y, the form of Liu and Zhan 1997 Lemma 5.1 pages 388 and
389, which integrates over t from y to 2 y. burst-20261210 S7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_principal_long

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- P0088 page 15. The fixed window energy over Y / 4 to Y is the sum of the integrals over the
two dyadic ranges. -/
theorem additiveSquareEnergy_eq_dyadic (Y u : ℝ) (c : ℕ → ℂ) (hY : 0 ≤ Y) :
    additiveSquareEnergy Y u c =
      (∫ t in Y / 4..Y / 2, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) +
      ∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 := by
  have hI := S7Semiprime.additiveSquareEnergy_integrable Y u c
  have hmid : Y / 2 ∈ Set.uIcc (Y / 4) Y :=
    Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  have h1 := hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmid)
  have h2 := hI.mono_set (Set.uIcc_subset_uIcc hmid Set.right_mem_uIcc)
  unfold additiveSquareEnergy
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- LEAF: Liu and Zhan 1997 Lemma 5.1 form, CITED by P0088 page 15 with Mikawa and Peneva 2007
Lemma 2, principal case, long windows, lower dyadic range of t from Y / 4 to Y / 2.
Class HARD. -/
theorem leaf_principal_long_lower (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 4..windowY X ε / 2, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          (blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ))‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, h⟩ := S7PrincipalLong.leaf_semiprime_principal_long B ε hB hε hε'
  refine ⟨C, max X0 1, hC, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXnonneg : (0 : ℝ) ≤ X := by linarith
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg hXnonneg _
  have hfull := h X hX0 W hW1 hW2 u hu1 hu2
  let c : ℕ → ℂ := fun m => blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)
  have hmono := intervalIntegral.integral_mono_interval
      (le_refl (windowY X ε / 4))
      (show windowY X ε / 4 ≤ windowY X ε / 2 by linarith)
      (show windowY X ε / 2 ≤ windowY X ε by linarith)
      (Filter.Eventually.of_forall fun t : ℝ =>
        sq_nonneg ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖)
      (S7Semiprime.additiveSquareEnergy_integrable (windowY X ε) u c)
  refine hmono.trans ?_
  simpa [additiveSquareEnergy, c] using hfull

/-- LEAF: Liu and Zhan 1997 Lemma 5.1 form, CITED by P0088 page 15 with Mikawa and Peneva 2007
Lemma 2, principal case, long windows, upper dyadic range of t from Y / 2 to Y.
Class HARD. -/
theorem leaf_principal_long_upper (B ε : ℝ)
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
  sorry

/-- LEAF: Liu and Zhan 1997 Lemma 5.1 form, CITED by P0088 page 15 with Mikawa and Peneva 2007
Lemma 2, non principal case, long windows, lower dyadic range of t from Y / 4 to Y / 2.
Class HARD. -/
theorem leaf_nonprincipal_long_lower (B ε : ℝ)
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
  sorry

/-- LEAF: Liu and Zhan 1997 Lemma 5.1 form, CITED by P0088 page 15 with Mikawa and Peneva 2007
Lemma 2, non principal case, long windows, upper dyadic range of t from Y / 2 to Y.
Class HARD. -/
theorem leaf_nonprincipal_long_upper (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- The exact statement of `S7PrincipalLong.leaf_semiprime_principal_long` from the two dyadic
leaves. CONDITIONAL ON `leaf_principal_long_lower` and `leaf_principal_long_upper`. -/
theorem principal_long_of_dyadic (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_principal_long_lower B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_principal_long_upper B ε hB hε hε'
  refine ⟨C1 + C2, max (max X1 X2) 0, by positivity, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hX0 : 0 ≤ X := (le_max_right _ _).trans hX
  rw [additiveSquareEnergy_eq_dyadic _ _ _ (show 0 ≤ windowY X ε from Real.rpow_nonneg hX0 _)]
  have a := h1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) W hW1 hW2 u hu1 hu2
  have b := h2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) W hW1 hW2 u hu1 hu2
  calc _ ≤ C1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) + C2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        add_le_add a b
    _ = _ := by ring

/-- The exact statement of `S7Long.leaf_semiprime_nonprincipal_long` from the two dyadic
leaves. CONDITIONAL ON `leaf_nonprincipal_long_lower` and `leaf_nonprincipal_long_upper`. -/
theorem nonprincipal_long_of_dyadic (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_nonprincipal_long_lower B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_nonprincipal_long_upper B ε hB hε hε'
  refine ⟨C1 + C2, max (max X1 X2) 0, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hX0 : 0 ≤ X := (le_max_right _ _).trans hX
  rw [additiveSquareEnergy_eq_dyadic _ _ _ (show 0 ≤ windowY X ε from Real.rpow_nonneg hX0 _)]
  have a := h1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) W hW1 hW2 q hq1 hq2
    χ hχ hχ1 u hu1 hu2
  have b := h2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) W hW1 hW2 q hq1 hq2
    χ hχ hχ1 u hu1 hu2
  calc _ ≤ C1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) + C2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        add_le_add a b
    _ = _ := by ring

/-- Twin checks. -/
example : type_of% @principal_long_of_dyadic =
    type_of% @S7PrincipalLong.leaf_semiprime_principal_long := rfl

example : type_of% @nonprincipal_long_of_dyadic =
    type_of% @S7Long.leaf_semiprime_nonprincipal_long := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic.additiveSquareEnergy_eq_dyadic
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic.principal_long_of_dyadic
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic.nonprincipal_long_of_dyadic
