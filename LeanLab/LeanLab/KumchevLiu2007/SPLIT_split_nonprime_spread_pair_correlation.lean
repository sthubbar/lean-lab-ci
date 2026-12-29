import LeanLab.KumchevLiu2007.SPLIT_nonprime_root_correlation

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF. Partition the spread-pair sum into the moderate spread pairs, whose
root gap lies between the one sixth and one third powers of the window, and
the far spread pairs, whose root gap exceeds the one third power of the
window. This is the finite-sum partition used before the two spread
correlation estimates. -/
theorem split_nonprime_spread_pair_sum_split_r8q5 (X H B ε : ℝ)
    (hY : 1 ≤ windowY X ε) :
    ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) =
      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
                |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) +
        ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hle : windowY X ε ^ (1 / 6 : ℝ) ≤ windowY X ε ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  by_cases h1 : windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)|
  · by_cases h2 : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)
    · have h3 : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr h2
      rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg h3, add_zero]
    · have h3 : windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge h2
      have hconj : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
          |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hc => h2 hc.2
      rw [if_pos h1, if_neg hconj, if_pos h3, zero_add]
  · have h3 : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := by
      intro h; exact h1 (lt_of_le_of_lt hle h)
    have hconj : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
        |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hc => h1 hc.1
    rw [if_neg h1, if_neg hconj, if_neg h3, add_zero]

/-- LEAF. Bound the signed correlation over the moderate spread pairs, where
the root gap lies strictly above the one sixth power and at most the one third
power of the window. This is the first of the two estimates combined by the
assembly. -/
theorem split_nonprime_spread_pair_correlation_moderate_r8q5 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
                |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF. Bound the signed correlation over the far spread pairs, where the
root gap exceeds the one third power of the window. This is the second
estimate combined by the assembly. -/
theorem split_nonprime_spread_pair_correlation_far_r8q5 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- Assemble the target spread-pair correlation from the sum partition and the
moderate and far spread estimates. -/
theorem split_nonprime_spread_pair_correlation_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, moderate₁⟩ := split_nonprime_spread_pair_correlation_moderate_r8q5 A hA
  obtain ⟨B₂, hB₂, far₁⟩ := split_nonprime_spread_pair_correlation_far_r8q5 A hA
  refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, moderate₂⟩ :=
    moderate₁ B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, far₂⟩ :=
    far₁ B ((le_max_right _ _).trans hB) ε hεlo hεhi
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, C₁ + C₂, max X₁ X₂, add_pos hC₁ hC₂,
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ ((le_max_left X₁ X₂).trans hX)
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hx₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
  have hx₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
  have hθ₁ : H < windowY X ε ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_left η₁ η₂]))
  have hθ₂ : H < windowY X ε ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ η₂]))
  have h1 := moderate₂ X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have h2 := far₂ X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  rw [split_nonprime_spread_pair_sum_split_r8q5 X H B ε hYone]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) := add_le_add h1 h2
    _ = (C₁ + C₂) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

end
end LeanLab.KumchevLiu2007.Recut932
