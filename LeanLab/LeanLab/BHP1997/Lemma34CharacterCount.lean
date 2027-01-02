/-
Baker, Harman and Pintz 1997, pages 11, 19 and 43.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_Decomp488a_830

namespace LeanLab.BHP1997

open Classical Gallagher605

/-- Count characters for which a polynomial exceeds the threshold at some height.
One sample for each such character suffices for the hybrid mean value bound.
This supplies a cardinality estimate for the choice of exceptional set in display 5.1. -/
theorem lemma34_large_character_count (q N : ℕ) [NeZero q] (a : ℕ → ℂ)
    {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V) :
    ∃ D : Finset (DirichletCharacter ℂ q),
      (∀ χ, χ ∉ D → ∀ t : ℝ, |t| ≤ T → ‖characterPolynomial χ a N t‖ < V) ∧
      (D.card : ℝ) * V ^ 2 ≤ (4 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 N,
        ((q : ℝ) * (T + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := by
  classical
  let D := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => ∃ t : ℝ, |t| ≤ T ∧ V ≤ ‖characterPolynomial χ a N t‖)
  refine ⟨D, ?_, ?_⟩
  · intro χ hχ t ht
    exact lt_of_not_ge (fun hv => hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hv⟩))
  have hchoose (χ : DirichletCharacter ℂ q) :
      ∃ t : ℝ, χ ∈ D → |t| ≤ T ∧ V ≤ ‖characterPolynomial χ a N t‖ := by
    by_cases hχ : χ ∈ D
    · obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hχ).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hχ h).elim⟩
  choose t ht using hchoose
  let S (χ : DirichletCharacter ℂ q) : Finset ℝ := if χ ∈ D then {t χ} else ∅
  have hspace (χ : DirichletCharacter ℂ q) :
      (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|) := by
    intro u hu v hv hne
    by_cases hχ : χ ∈ D
    · have hu' : u = t χ := by simpa [S, hχ] using hu
      have hv' : v = t χ := by simpa [S, hχ] using hv
      exact (hne (hu'.trans hv'.symm)).elim
    · simp [S, hχ] at hu
  have hheight (χ : DirichletCharacter ℂ q) (u : ℝ) (hu : u ∈ S χ) : |u| ≤ T := by
    by_cases hχ : χ ∈ D
    · have hu' : u = t χ := by simpa [S, hχ] using hu
      rw [hu']
      exact (ht χ hχ).1
    · exfalso
      simp [S, hχ] at hu
  have hval (χ : DirichletCharacter ℂ q) :
      (if χ ∈ D then V ^ 2 else 0) ≤ ∑ u ∈ S χ, ‖characterPolynomial χ a N u‖ ^ 2 := by
    by_cases hχ : χ ∈ D
    · simpa [S, hχ] using pow_le_pow_left₀ hV (ht χ hχ).2 2
    · simp [S, hχ]
  have hcount : (∑ χ : DirichletCharacter ℂ q, if χ ∈ D then V ^ 2 else 0) =
      (D.card : ℝ) * V ^ 2 := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  rw [← hcount]
  exact (Finset.sum_le_sum (fun χ _ => hval χ)).trans
    (SplitDecomp488a830.leaf_sampled_hybrid_mean_value q N a S hT hspace hheight)

end LeanLab.BHP1997
