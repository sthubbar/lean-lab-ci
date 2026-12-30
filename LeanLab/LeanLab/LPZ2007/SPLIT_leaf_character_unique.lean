import LeanLab.LPZ2007.SPLIT_leaf_isRealChar

/-!
Split of `leaf_character_unique` in `LeanLab.LPZ2007.SPLIT_iwaniec_faithful`.
The uniqueness of the non-principal character carrying a zero in the region is broken into
three steps: a zero in the region has zero imaginary part, a non-principal character with a
zero in the region is real valued, and at most one real valued non-principal character modulo
`q` has a real zero in the region.

AI wrote this Lean code. Goldbach is open.
-/

noncomputable section

namespace LeanLab.LPZ2007

namespace IwaniecFaithful

/-- LEAF: step one, a zero of a non-principal character in the region has zero imaginary
part. -/
theorem leaf_zero_imaginary_part {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ρ.im = 0 := by
  sorry

/-- CONDITIONAL on `leaf_distinct_chars_no_zeros`. The conjugation proof supplies real-valuedness. -/
theorem leaf_character_real_part {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ∀ a, (χ a).im = 0 := by
  exact leaf_isRealChar_split hq χ ρ hχ hre hzero

/-- CONDITIONAL on `leaf_distinct_chars_no_zeros` in Iwaniec's region. -/
theorem leaf_real_characters_unique {q : ℕ} (hq : 3 ≤ q) :
    ∀ χ χ' : DirichletCharacter ℂ q,
      χ ≠ 1 → (∀ a, (χ a).im = 0) →
      (∃ ρ : ℂ, ρ.im = 0 ∧ 1 - 1 / thetaInv q ρ.im < ρ.re ∧ Lfun χ ρ = 0) →
      χ' ≠ 1 → (∀ a, (χ' a).im = 0) →
      (∃ ρ' : ℂ, ρ'.im = 0 ∧ 1 - 1 / thetaInv q ρ'.im < ρ'.re ∧ Lfun χ' ρ' = 0) →
      χ' = χ := by
  intro χ χ' hχ _ hρ hχ' _ hρ'
  obtain ⟨ρ, _, hre, hzero⟩ := hρ
  obtain ⟨ρ', _, hre', hzero'⟩ := hρ'
  by_contra hne
  rcases leaf_distinct_chars_no_zeros hq χ χ' ρ ρ' hχ hχ' hne hzero hzero' with hout | hout
  · exact (not_lt_of_ge hout) hre
  · exact (not_lt_of_ge hout) hre'

/-- Assembly of `leaf_character_unique` from the three leaves. -/
theorem leaf_character_unique_split {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0)
    (χ' : DirichletCharacter ℂ q) (ρ' : ℂ)
    (hχ' : χ' ≠ 1) (hre' : 1 - 1 / thetaInv q ρ'.im < ρ'.re) (hzero' : Lfun χ' ρ' = 0) :
    χ' = χ := by
  have him : ρ.im = 0 := leaf_zero_imaginary_part hq χ ρ hχ hre hzero
  have hreal : ∀ a, (χ a).im = 0 := leaf_character_real_part hq χ ρ hχ hre hzero
  have him' : ρ'.im = 0 := leaf_zero_imaginary_part hq χ' ρ' hχ' hre' hzero'
  have hreal' : ∀ a, (χ' a).im = 0 := leaf_character_real_part hq χ' ρ' hχ' hre' hzero'
  exact leaf_real_characters_unique hq χ χ' hχ hreal ⟨ρ, him, hre, hzero⟩
    hχ' hreal' ⟨ρ', him', hre', hzero'⟩

end IwaniecFaithful

end LeanLab.LPZ2007
