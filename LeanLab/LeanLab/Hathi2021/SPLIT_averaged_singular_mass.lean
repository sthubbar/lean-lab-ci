/-
Split of the theorem averaged_singular_mass in Decomp570a into four leaf estimates:
two counting estimates for the admissible exponent tuples in the two congruence
branches modulo three, and two averaged mass estimates for those branches. The
assembly theorem averaged_singular_mass_split proves the exact target statement
from the four leaves with no sorry and does not use the target.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp570a

open Finset Real MeasureTheory Filter Topology LeanLab.Hathi2021.Decomp115

namespace LeanLab.Hathi2021.Decomp570a

open Decomp319a

/-- LEAF: counting step on the branch where n₁ and n₂ are congruent modulo three.
For every C above one and all sufficiently large ordered odd pairs with n₁ at most
C times n₂, the number of exponent tuples with every entry at least four, both
residuals at least two and both residuals avoiding the class two modulo three is
at least one half of L n₁ to the power 82. -/
theorem admissible_tuple_count_same_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 = n₂ % 3 →
      (1 / 2 : ℝ) * L n₁ ^ 82 ≤
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
  sorry

/-- LEAF: counting step on the branch where n₁ and n₂ are congruent to different
classes modulo three. For every C above one and all sufficiently large ordered odd
pairs with n₁ at most C times n₂, the number of exponent tuples with every entry at
least four, both residuals at least two and both residuals avoiding the class two
modulo three is at least one quarter of L n₁ to the power 82. -/
theorem admissible_tuple_count_diff_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 ≠ n₂ % 3 →
      (1 / 4 : ℝ) * L n₁ ^ 82 ≤
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := by
  sorry

/-- LEAF: averaging step on the branch where n₁ and n₂ are congruent modulo three.
For every C above one and all sufficiently large ordered odd pairs with that
congruence and n₁ at most C times n₂, the singular series product mass is at least
566388 over 50000 times the number of admissible exponent tuples. -/
theorem admissible_mass_sum_same_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 = n₂ % 3 →
      (566388 / 50000 : ℝ) *
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) ≤
        singularMass n₁ n₂ := by
  sorry

/-- LEAF: averaging step on the branch where n₁ and n₂ are congruent to different
classes modulo three. For every C above one and all sufficiently large ordered odd
pairs with that separation and n₁ at most C times n₂, the singular series product
mass is at least 566388 over 25000 times the number of admissible exponent tuples. -/
theorem admissible_mass_sum_diff_residue_v9r3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      n₁ % 3 ≠ n₂ % 3 →
      (566388 / 25000 : ℝ) *
        ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
          (∀ j, 4 ≤ (ν j).val) ∧
          2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
          ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
          ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) ≤
        singularMass n₁ n₂ := by
  sorry

/-- The target statement averaged_singular_mass assembled from the four leaf
estimates by splitting on the congruence of n₁ and n₂ modulo three. -/
theorem averaged_singular_mass_split (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ,
      Odd n₁ → Odd n₂ → N₀ ≤ n₂ → n₂ < n₁ → (n₁ : ℝ) ≤ C * n₂ →
      (566388 / 100000 : ℝ) * L n₁ ^ 82 ≤ singularMass n₁ n₂ := by
  obtain ⟨N₁, h₁⟩ := admissible_tuple_count_same_residue_v9r3p C hC
  obtain ⟨N₂, h₂⟩ := admissible_tuple_count_diff_residue_v9r3p C hC
  obtain ⟨N₃, h₃⟩ := admissible_mass_sum_same_residue_v9r3p C hC
  obtain ⟨N₄, h₄⟩ := admissible_mass_sum_diff_residue_v9r3p C hC
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro n₁ n₂ ho₁ ho₂ hn hlt hratio
  have hN₁ : N₁ ≤ n₂ :=
    le_trans (le_max_left N₁ N₂)
      (le_trans (le_max_left (max N₁ N₂) (max N₃ N₄)) hn)
  have hN₂ : N₂ ≤ n₂ :=
    le_trans (le_max_right N₁ N₂)
      (le_trans (le_max_left (max N₁ N₂) (max N₃ N₄)) hn)
  have hN₃ : N₃ ≤ n₂ :=
    le_trans (le_max_left N₃ N₄)
      (le_trans (le_max_right (max N₁ N₂) (max N₃ N₄)) hn)
  have hN₄ : N₄ ≤ n₂ :=
    le_trans (le_max_right N₃ N₄)
      (le_trans (le_max_right (max N₁ N₂) (max N₃ N₄)) hn)
  by_cases hsame : n₁ % 3 = n₂ % 3
  · have hcnt := h₁ n₁ n₂ ho₁ ho₂ hN₁ hlt hratio hsame
    have hav := h₃ n₁ n₂ ho₁ ho₂ hN₃ hlt hratio hsame
    have hmul := mul_le_mul_of_nonneg_left hcnt
      (by norm_num : (0 : ℝ) ≤ 566388 / 50000)
    calc
      (566388 / 100000 : ℝ) * L n₁ ^ 82
          = (566388 / 50000 : ℝ) * ((1 / 2 : ℝ) * L n₁ ^ 82) := by ring
      _ ≤ (566388 / 50000 : ℝ) *
            ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
              (∀ j, 4 ≤ (ν j).val) ∧
              2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
              ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := hmul
      _ ≤ singularMass n₁ n₂ := hav
  · have hcnt := h₂ n₁ n₂ ho₁ ho₂ hN₂ hlt hratio hsame
    have hav := h₄ n₁ n₂ ho₁ ho₂ hN₄ hlt hratio hsame
    have hmul := mul_le_mul_of_nonneg_left hcnt
      (by norm_num : (0 : ℝ) ≤ 566388 / 25000)
    calc
      (566388 / 100000 : ℝ) * L n₁ ^ 82
          = (566388 / 25000 : ℝ) * ((1 / 4 : ℝ) * L n₁ ^ 82) := by ring
      _ ≤ (566388 / 25000 : ℝ) *
            ((Finset.univ.filter (fun ν : Fin 82 → Fin (⌊L n₁⌋₊ + 1) =>
              (∀ j, 4 ≤ (ν j).val) ∧
              2 ≤ (n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              2 ≤ (n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val ∧
              ((n₁ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2 ∧
              ((n₂ : ℤ) - ∑ j, (2 : ℤ) ^ (ν j).val) % 3 ≠ 2)).card : ℝ) := hmul
      _ ≤ singularMass n₁ n₂ := hav

end LeanLab.Hathi2021.Decomp570a

#print axioms LeanLab.Hathi2021.Decomp570a.averaged_singular_mass_split
