/-
Split of leaf_principal_prime_sum into smaller leaves: the unit bridge at prime
arguments, the pointwise principal character value on primes, the filter split of
the kept sum, the vanishing divisor-prime part and the coprime-prime part dropping
the character. No existing statement is changed and no new definition is introduced.
-/
import LeanLab.BHP1997.SPLIT_kept52_prime_32

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Bridge between the `ZMod q` unit condition and not dividing the modulus,
at prime arguments. This is the hypothesis-level step that lets a prime dividing
the modulus be read off as a non-unit. -/
theorem leaf_isUnit_prime_iff_not_dvd {q : ℕ} {p : ℕ} (hp : p.Prime) :
    IsUnit (p : ZMod q) ↔ ¬ p ∣ q := by
  exact ZMod.isUnit_prime_iff_not_dvd hp

/-- LEAF: Pointwise value of the principal character at a prime argument: one when
the prime does not divide the modulus, zero otherwise. This is the term-level step
of the proof. -/
theorem leaf_principal_char_prime_value {q : ℕ} {p : ℕ} (hp : p.Prime) :
    (1 : DirichletCharacter ℂ q) (p : ZMod q) = if p ∣ q then (0 : ℂ) else 1 := by
  by_cases hdiv : p ∣ q
  · have hnonunit : ¬ IsUnit (p : ZMod q) :=
      fun hu => (leaf_isUnit_prime_iff_not_dvd hp).mp hu hdiv
    simp [hdiv, MulChar.map_nonunit _ hnonunit]
  · rw [ite_eq_right hdiv, MulChar.one_apply ((leaf_isUnit_prime_iff_not_dvd hp).mpr hdiv)]

/-- LEAF: Split the kept prime sum into the part where the prime divides the modulus
and the part where it does not. This is the finite-set decomposition step of the
proof. -/
theorem leaf_prime_sum_filter_split {q : ℕ} (S : Finset ℕ) (t : ℝ) :
    ∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => p ∣ q),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t +
        ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t := by
  exact (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => p ∣ q)
    (fun p : ℕ => (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)).symm

/-- LEAF: The part of the kept prime sum over the primes dividing the modulus
vanishes, since the principal character is zero on those non-unit arguments. This
is the divisor-prime step of the proof. -/
theorem leaf_divisor_prime_char_sum {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S.filter (fun p : ℕ => p ∣ q),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp hp
  rw [leaf_principal_char_prime_value (hS p hpS), ite_eq_left hdiv, zero_div]

/-- LEAF: On the primes not dividing the modulus the principal character equals one,
so the kept prime sum drops the character factor. This is the coprime-prime step of
the proof. -/
theorem leaf_coprime_prime_char_sum {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp hp
  rw [leaf_principal_char_prime_value (hS p hpS), ite_eq_right hdiv]

/-- The exact statement of leaf_principal_prime_sum, proved from the leaves above. -/
theorem leaf_principal_prime_sum_split {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), (1 : ℂ) / (p : ℂ) ^ Thm4.half t := by
  rw [leaf_prime_sum_filter_split S t, leaf_divisor_prime_char_sum hq S hS t, zero_add]
  exact leaf_coprime_prime_char_sum hq S hS t

end LeanLab.BHP1997.DecompC165d
