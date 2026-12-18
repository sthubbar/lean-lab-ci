/-
P0069 Baker Harman Pintz 1997, Theorem 1, a twin route with a coprimality
support hypothesis on the short variable b of Theorem 2.
This file: FREE-nv-6 task10701 split of leaf_minor_local_energy512_coprime.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Theorem1CoprimeTwinS72
import LeanLab.BHP1997.S4LocalEnergyFinal
import LeanLab.BHP1997.Decomp561d

namespace LeanLab.BHP1997.DecompF10701
open Classical Complex Thm2 MeasureTheory Set
open LeanLab.BHP1997.Section2MS
open LeanLab.BHP1997.Theorem1CoprimeTwinS72
open LeanLab.BHP1997.S4LocalEnergy
open LeanLab.BHP1997.Decomp561d

/-- LEAF: From Theorem2With hypothesis iv (multiplicative window moment) to a uniform
bound on characterEnergy561 for all q ≤ Q. This is the gap between the paper's
hypothesis and the S4LocalEnergy split's input. -/
theorem leaf_char_energy_from_hypothesis_iv :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v E =>
        (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
            characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q
              (E A x q) ≤ C * length512 ε x * Real.log x ^ (-A))) := by
  sorry

/-- LEAF: The local minor arc energy bound from the S4LocalEnergy split, assuming
the coprimality support and the character energy bound. This is exactly the
statement of S4LocalEnergyFinal.s4_local_energy_from_characters_coprime with
the character energy hypothesis made explicit. -/
theorem leaf_local_energy_from_char_energy_and_coprime :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v E =>
        (∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0) →
        (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
            characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q
              (E A x q) ≤ C * length512 ε x * Real.log x ^ (-A)) →
        ∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
            localMinorEnergy512 ε D x (b x) ζ ≤
              C * length512 ε x * Real.log x ^ (-L)) := by
  intro B
  exact S4LocalEnergy.s4_local_energy_from_characters_coprime B

/-- LEAF: The CoprimeSupport predicate implies the unfolded coprimality condition
used in leaf_local_energy_from_char_energy_and_coprime. This is a trivial
unfolding but makes the assembly chain cleaner. -/
theorem leaf_coprime_support_unfolded :
    ∀ (ε : ℝ) (b : ℝ → ℕ → ℂ), CoprimeSupport ε b →
      (∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0) := by
  intro ε b h
  exact h

/-- Assembly theorem: the corrected local minor arc energy bound with coprimality
support, proved from the three leaves above. This statement is character-for-
character identical to Theorem1CoprimeTwinS72.leaf_minor_local_energy512_coprime. -/
theorem leaf_minor_local_energy512_coprime_F10701 :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun _ b _ _ _ => CoprimeSupport ε b →
        ∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
            localMinorEnergy512 ε D x (b x) ζ ≤
              C * length512 ε x * Real.log x ^ (-L)) := by
  intro B
  have h₁ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v E =>
        (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
            characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q
              (E A x q) ≤ C * length512 ε x * Real.log x ^ (-A))) := by
    apply leaf_char_energy_from_hypothesis_iv
  have h₂ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v E =>
        (∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0) →
        (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
            characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q
              (E A x q) ≤ C * length512 ε x * Real.log x ^ (-A)) →
        ∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
            localMinorEnergy512 ε D x (b x) ζ ≤
              C * length512 ε x * Real.log x ^ (-L)) := by
    apply leaf_local_energy_from_char_energy_and_coprime
  have h₃ : ∀ (ε : ℝ) (b : ℝ → ℕ → ℂ), CoprimeSupport ε b →
      (∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0) := by
    apply leaf_coprime_support_unfolded
  -- Assemble the three leaves to get the final result
  obtain ⟨ε₁, hε₁, h₁'⟩ := h₁
  obtain ⟨ε₂, hε₂, h₂'⟩ := h₂
  refine' ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε₀ => _⟩
  have h₁'' := h₁' ε hε (lt_of_lt_of_le hε₀ (min_le_left _ _))
  have h₂'' := h₂' ε hε (lt_of_lt_of_le hε₀ (min_le_right _ _))
  simpa [Theorem2With] using
    fun a b u v E => by
      intro hcop
      have hchar := h₁'' a b u v E
      have hlocal := h₂'' a b u v E (h₃ ε b hcop) hchar
      exact hlocal

end LeanLab.BHP1997.DecompF10701