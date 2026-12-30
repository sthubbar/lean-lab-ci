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
  -- `IsUnit (p : ZMod q)` is equivalent to `Nat.Coprime p q`.
  have h := (ZMod.isUnit_iff (n := p) (N := q))
  -- For a prime, `Coprime p q` is the same as `¬ p ∣ q`.
  simpa [hp.coprime_iff_not_dvd] using h

/-- LEAF: Pointwise value of the principal character at a prime argument: one when
the prime does not divide the modulus, zero otherwise. This is the term-level step
of the proof. -/
theorem leaf_principal_char_prime_value {q : ℕ} {p : ℕ} (hp : p.Prime) :
    (1 : DirichletCharacter ℂ q) (p : ZMod q) = if p ∣ q then (0 : ℂ) else 1 := by
  by_cases h : p ∣ q
  · have hunit : ¬ IsUnit (p : ZMod q) := by
      intro hU
      have : ¬ p ∣ q := (leaf_isUnit_prime_iff_not_dvd (q:=q) (p:=p) hp).mp hU
      exact this h
    simp [DirichletCharacter.one_apply, h, hunit] 
  · have hunit : IsUnit (p : ZMod q) :=
      (leaf_isUnit_prime_iff_not_dvd (q:=q) (p:=p) hp).mpr h
    simp [DirichletCharacter.one_apply, h, hunit]

/-- LEAF: Split the kept prime sum into the part where the prime divides the modulus
and the part where it does not. This is the finite-set decomposition step of the
proof. -/
theorem leaf_prime_sum_filter_split {q : ℕ} (S : Finset ℕ) (t : ℝ) :
    ∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => p ∣ q),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t +
        ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t := by
  classical
  have := Finset.sum_filter_add_not (s := S)
      (p := fun p : ℕ => p ∣ q)
      (f := fun p => (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)
  simpa [Finset.filter_true_of_mem] using this

/-- LEAF: The part of the kept prime sum over the primes dividing the modulus
vanishes, since the principal character is zero on those non-unit arguments. This
is the divisor-prime step of the proof. -/
theorem leaf_divisor_prime_char_sum {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S.filter (fun p : ℕ => p ∣ q),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t = 0 := by
  sorry

/-- LEAF: On the primes not dividing the modulus the principal character equals one,
so the kept prime sum drops the character factor. This is the coprime-prime step of
the proof. -/
theorem leaf_coprime_prime_char_sum {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t := by
  sorry

/-- The exact statement of leaf_principal_prime_sum, proved from the leaves above. -/
theorem leaf_principal_prime_sum_split {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), (1 : ℂ) / (p : ℂ) ^ Thm4.half t := by
  rw [leaf_prime_sum_filter_split S t, leaf_divisor_prime_char_sum hq S hS t, zero_add]
  exact leaf_coprime_prime_char_sum hq S hS t

end LeanLab.BHP1997.DecompC165d
