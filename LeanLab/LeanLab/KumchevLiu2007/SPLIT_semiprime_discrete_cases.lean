/-
P0088 page 5 hypothesis A2.2 and page 15, the HARD leaf
`S7Semiprime.leaf_semiprime_fixed_energy_discrete` split by the character, as in Liu and Zhan
1997 Lemma 5.1 where the principal character carries the model and the others do not. A
primitive character equal to the trivial one has level 1, so the principal case is the
statement without characters that the products p r with z0 at most p at most r are counted
in almost all short square windows by their discrete density; the non principal case has no
model term and is a twisted sum. burst-20261210 S7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_fixed_window_parts

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Cases

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, CITED there to the methods of Huxley and to Mikawa and Peneva 2007
Lemma 2, the principal character: the products p r with z0 at most p at most r in the square
windows from t to t + u differ from the sum of their discrete density, the sum over primes p
from z0 with p * p at most m of 1 / (p log(m / p)), by a mean square at most C W ^ 2 times
(log X ^ B) ^ (-4), for u from Y^(3/5) to 3 W. Class HARD. -/
theorem leaf_semiprime_discrete_principal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF: P0088 page 15, CITED there to the methods of Huxley and to Mikawa and Peneva 2007
Lemma 2, a non principal primitive character chi of level q at most log X ^ B: the products
p r with z0 at most p at most r twisted by chi have fixed window energy at most C W ^ 2 times
(log X ^ B) ^ (-4), for u from Y^(3/5) to 3 W. Class HARD. -/
theorem leaf_semiprime_discrete_nonprincipal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- A primitive Dirichlet character equal to the trivial character has level 1. -/
theorem level_eq_one_of_primitive_one {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h1 : χ = 1) : q = 1 := by
  have : NeZero q := ⟨by omega⟩
  have h := hχ
  rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at h
  exact h.symm

/-- P0088 page 15, the exact statement of `S7Semiprime.leaf_semiprime_fixed_energy_discrete`,
from the principal and non principal leaves: for chi = 1 the level is 1, every integer is a
unit mod 1 and the coefficient is the weight minus the density; otherwise the model term
vanishes. CONDITIONAL ON `leaf_semiprime_discrete_principal` and
`leaf_semiprime_discrete_nonprincipal`. -/
theorem semiprime_fixed_energy_discrete_of_cases (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_semiprime_discrete_principal B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_semiprime_discrete_nonprincipal B ε hB hε hε'
  refine ⟨C1 + C2, max (max X1 X2) 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hP : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _) _)
  by_cases h : χ = 1
  · obtain rfl := level_eq_one_of_primitive_one hq1 χ hχ h
    have hcoef : squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
        (fun m => ((∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) =
        (fun m => blockSquareSemiprimeWeight X B ε m -
          ((∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) := by
      funext m
      have hm : χ (m : ZMod 1) = 1 := by
        rw [h]
        exact MulChar.one_apply (isUnit_of_subsingleton _)
      simp only [squareCharacterCoefficient, if_pos h, hm, mul_one]
    rw [hcoef]
    have := h1 X hx1 W hW1 hW2 u hu1 hu2
    nlinarith
  · have hcoef : squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
        (fun m => ((∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) =
        (fun m => blockSquareSemiprimeWeight X B ε m * χ m) := by
      funext m
      simp only [squareCharacterCoefficient, if_neg h, sub_zero]
    rw [hcoef]
    have := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ h u hu1 hu2
    nlinarith

/-- The twin check against the S7 discrete leaf. -/
example : type_of% @semiprime_fixed_energy_discrete_of_cases =
    type_of% @S7Semiprime.leaf_semiprime_fixed_energy_discrete := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S7Cases

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Cases.level_eq_one_of_primitive_one
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Cases.semiprime_fixed_energy_discrete_of_cases
