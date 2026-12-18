/-
P0093 page 158 final sentence. Reflection of character prime sums.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Base280b
import Mathlib.NumberTheory.MulChar.Lemmas

namespace LeanLab.Linnik1951

open scoped ComplexConjugate

/-- P0093 page 158 final sentence and page 159 character sum definition.
Reflection of the phase conjugates the character weighted prime series. -/
theorem character_prime_reflect357 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (α : ℝ) :
    characterPrime280 (star χ) N α = conj (characterPrime280 χ N (-α)) := by
  unfold characterPrime280
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro p
  simp only [MulChar.star_apply, RCLike.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- P0093 page 158 final sentence. The reflected square norm equals the
square norm for the conjugate character on the positive side. -/
theorem character_norm_reflect357 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (α : ℝ) :
    ‖characterPrime280 χ N (-α)‖ = ‖characterPrime280 (star χ) N α‖ := by
  rw [character_prime_reflect357, Complex.norm_conj]

/-- P0093 page 159 before equation 5.1. Character weighting preserves the
uniform geometric majorant of the damped prime series. -/
theorem continuous_character_prime357 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 1 ≤ N) : Continuous (characterPrime280 χ N) := by
  unfold characterPrime280
  apply continuous_tsum
    (u := fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N))
  · intro p
    fun_prop
  · exact (damping_summable111 N hN).comp_injective Nat.Primes.coe_nat_injective
  · intro p α
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (χ.norm_le_one _)

end LeanLab.Linnik1951
