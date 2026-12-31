/-
Split of the sealed statement mcCurley_at_level into six leaves: reality of
the zero, nonprincipality of the character, real character values, simplicity
of the zero, uniqueness of the character, and uniqueness of the zero at a
fixed character. The leaves combine directly into the sealed statement by
conjunction introduction. No existing statement is changed.
-/
import LeanLab.ChenExplicit.Decomp1552bL72PrimeSum

namespace LeanLab.ChenExplicit.L72PrimeSum

open Finset Real DirichletCharacter
open scoped Classical
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_le_log vonMangoldt_nonneg)

/-- LEAF. Reality of the zero. A zero of a character L function in the
narrowed McCurley region with real part below one has zero imaginary part.
This is the real-axis step of the classification. -/
theorem leaf_mcCurley_zero_im_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : ρ.im = 0 := by
  sorry

/-- LEAF. Nonprincipality of the character. A character whose L function
vanishes in the narrowed McCurley region with real part below one is not the
principal character. This removes the principal character case. -/
theorem leaf_mcCurley_character_ne_one_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {ρ : ℂ} (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : χ ≠ 1 := by
  sorry

/-- LEAF. Real values of the character. If a character L function of modulus q
vanishes in the narrowed McCurley region below one, every value of that
character has zero imaginary part. This is the real-valuedness step. -/
theorem leaf_mcCurley_values_im_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : ∀ a, (χ a).im = 0 := by
  sorry

/-- LEAF. Simplicity of the zero. A zero in the narrowed McCurley region with
real part below one is a simple zero, so the analytic order of the L function
at that zero equals one. -/
theorem leaf_mcCurley_order_one_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : analyticOrderAt χ.LFunction ρ = 1 := by
  sorry

/-- LEAF. Uniqueness across characters. Two character L functions of the same
modulus that vanish in the narrowed McCurley region below one belong to the
same character. This is the character-uniqueness step. -/
theorem leaf_mcCurley_character_unique_x4k9 {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}
    {ρ η : ℂ} (hρlt : ρ.re < 1) (hρwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hρz : χ.LFunction ρ = 0) (hηlt : η.re < 1)
    (hηwide : 1 - mcCurleyWidth q η.im ≤ η.re) (hηz : ψ.LFunction η = 0) : ψ = χ := by
  sorry

/-- LEAF. Uniqueness at a fixed character. A character L function of modulus q
has at most one zero in the narrowed McCurley region with real part below one.
This is the zero-uniqueness step. -/
theorem leaf_mcCurley_zero_unique_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {ρ η : ℂ} (hρlt : ρ.re < 1) (hρwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hρz : χ.LFunction ρ = 0) (hηlt : η.re < 1)
    (hηwide : 1 - mcCurleyWidth q η.im ≤ η.re) (hηz : χ.LFunction η = 0) : η = ρ := by
  sorry

theorem mcCurley_at_level_split : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
    ρ.re < 1 → 1 - mcCurleyWidth q ρ.im ≤ ρ.re → χ.LFunction ρ = 0 →
    ρ.im = 0 ∧ χ ≠ 1 ∧ (∀ a, (χ a).im = 0) ∧ analyticOrderAt χ.LFunction ρ = 1 ∧
      ∀ (ψ : DirichletCharacter ℂ q) (η : ℂ), η.re < 1 →
        1 - mcCurleyWidth q η.im ≤ η.re → ψ.LFunction η = 0 → ψ = χ ∧ η = ρ := by
  intro q _ χ ρ hlt hwide hz
  refine ⟨leaf_mcCurley_zero_im_x4k9 hlt hwide hz,
    leaf_mcCurley_character_ne_one_x4k9 hlt hwide hz,
    leaf_mcCurley_values_im_x4k9 hlt hwide hz,
    leaf_mcCurley_order_one_x4k9 hlt hwide hz, ?_⟩
  intro ψ η hηlt hηwide hηz
  have hψχ : ψ = χ := leaf_mcCurley_character_unique_x4k9 hlt hwide hz hηlt hηwide hηz
  have hχη : χ.LFunction η = 0 := hψχ ▸ hηz
  exact ⟨hψχ, leaf_mcCurley_zero_unique_x4k9 hlt hwide hz hηlt hηwide hχη⟩

end LeanLab.ChenExplicit.L72PrimeSum
