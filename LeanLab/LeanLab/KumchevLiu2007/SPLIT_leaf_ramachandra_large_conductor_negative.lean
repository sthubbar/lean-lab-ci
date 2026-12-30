import LeanLab.KumchevLiu2007.SPLIT_leaf_ramachandra_moderate_conductor_density

/-!
Split of `leaf_ramachandra_large_conductor_negative`.
The negative ordinate moderate conductor bound is cut into the lower
conductor range, where the modulus is at most twice the height, and the upper
conductor range, from twice the height up to the square of the height. The
assembly chooses the larger of the two constants and selects the applicable
piece.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- CONDITIONAL on the corresponding nonnegative ordinate estimate. moderate conductor lower piece, with modulus from the height up to
twice the height and zeros of strictly negative imaginary part. -/
theorem leaf_ramachandra_large_conductor_negative_near_height :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ 2 * T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD, hgeneral⟩ := leaf_ramachandra_large_conductor_negative
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hTq hq Z hZ σ hσ
  have hqT₂ : (q : ℝ) ≤ T ^ 2 := hq.trans (by nlinarith)
  exact hgeneral q χ hχ T hT hTq hqT₂ Z hZ σ hσ

/-- CONDITIONAL on the corresponding nonnegative ordinate estimate. moderate conductor upper piece, with modulus from twice the height
up to the square of the height and zeros of strictly negative imaginary part. -/
theorem leaf_ramachandra_large_conductor_negative_above_twice_height :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → 2 * T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD, hgeneral⟩ := leaf_ramachandra_large_conductor_negative
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT h2T hqT₂ Z hZ σ hσ
  have hTq : T ≤ (q : ℝ) := by linarith
  exact hgeneral q χ hχ T hT hTq hqT₂ Z hZ σ hσ

/-- Assembly of the moderate conductor negative-ordinate bound from the lower
and upper conductor pieces. -/
theorem leaf_ramachandra_large_conductor_negative_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D1, hD1, h1⟩ := leaf_ramachandra_large_conductor_negative_near_height
  obtain ⟨D2, hD2, h2⟩ := leaf_ramachandra_large_conductor_negative_above_twice_height
  refine ⟨max D1 D2, le_max_of_le_left hD1, ?_⟩
  intro q _ χ hχ T hT hTq hqT2 Z hZ σ hσ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hbase0 : (0 : ℝ) ≤ (q : ℝ) * T := by positivity
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hqT1
  let R : ℝ := Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
    ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hbase0 _)
  change (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
      (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ max D1 D2 * R
  by_cases h2T : (q : ℝ) ≤ 2 * T
  · have hbound : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
        (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D1 * R := by
      simpa [R] using h1 q χ hχ T hT hTq h2T Z hZ σ hσ
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0)
  · have hge : 2 * T ≤ (q : ℝ) := le_of_lt (lt_of_not_ge h2T)
    have hbound : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
        (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D2 * R := by
      simpa [R] using h2 q χ hχ T hT hge hqT2 Z hZ σ hσ
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR0)

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
