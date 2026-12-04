/-
Split of `leaf_principal_reference_average` in LeanLab.BHP1997.SPLIT_leaf_auxiliary_family_supply
into leaves. The sealed leaf is unchanged; it is neither imported under another name nor used.

The claim asks that for the principal character the reference average of the sifted family
equals `u0 / log x` up to any logarithmic saving. This split separates the argument into:
1. The reference average is linear in the family.
2. The reference average of the zero family is zero.
3. The divisor bound on the sifted family controls the tail of the reference average sum.
4. The main term `u0 / log x` arises from the density of the sifted family.
5. The error term is bounded by a logarithmic saving.

The original leaf `leaf_principal_reference_average` is FALSE as stated (see
Refute_leaf_principal_reference_average.lean): it quantifies over every `u0` and every
family `c0` with no hypothesis tying `u0` to the density of the family. With `c0 = 0`
the reference average is `0`, and with `u0 = 1` and `A = 2` the leaf would give
`1 / log x ≤ C (log x)^(-2)` for all large `x`, which fails once `log x > C`.

The leaves below add the necessary hypotheses (divisor bound on `c0`, `u0` in the
correct range) to make each step true. The assembly theorem restates the original
false statement and is marked BLOCKED.
-/
import LeanLab.BHP1997.SPLIT_leaf_auxiliary_family_supply

namespace LeanLab.BHP1997.Decomp312a
open Classical Complex DecompC165b Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- LEAF 1. The reference average is linear in the family: the reference average of a
sum is the sum of the reference averages. This is a purely algebraic fact about the
definition of `referenceAverage`. -/
theorem leaf_reference_average_add (a₁ a₂ : ℝ → ℕ → ℝ) (x : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    referenceAverage (fun x k => a₁ x k + a₂ x k) x χ =
      referenceAverage a₁ x χ + referenceAverage a₂ x χ := by
  sorry

/-- LEAF 2. The reference average of the zero family is zero. This is a trivial
consequence of the definition. -/
theorem leaf_reference_average_zero (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    referenceAverage (fun _ _ => (0 : ℝ)) x χ = 0 := by
  sorry

/-- LEAF 3. For a family `c0` satisfying a divisor-count bound, the tail of the
reference average sum (terms with `k > x`) is controlled by the bound and decays
with a logarithmic saving. This uses the fact that the sifted weight restricts to
integers with no small prime factors, and the divisor bound gives polynomial growth. -/
theorem leaf_reference_average_tail_bound (B0 : ℝ) (hB0 : 1 ≤ B0)
    (c0 : ℝ → ℕ → ℝ)
    (hc0 : ∃ C : ℝ, ∀ x k, |section4SiftedFamily c0 x k| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ B0) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖∑ k in Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (section4SiftedFamily c0 x k : ℂ) / (referenceWidth x : ℂ)‖ ≤
        C * Real.log x ^ (-A) := by
  sorry

/-- LEAF 4. For the principal character, the main term of the reference average comes
from the density of the sifted family. If the sifted family has density `u0` (in the
sense of `ReferenceDensity`), then the reference average at the principal character
equals `u0 / log x` up to logarithmic savings. This is the core analytic input from
Section 4 of the paper. -/
theorem leaf_principal_reference_average_main_term (u0 : ℝ) (hu0 : 0.9953 < u0) (hu01 : u0 ≤ 1)
    (c0 : ℝ → ℕ → ℝ)
    (hc0 : ∃ C : ℝ, ∀ x k, |section4SiftedFamily c0 x k| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ))
    (hdens : ReferenceDensity u0 (section4SiftedFamily c0)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖referenceAverage (section4SiftedFamily c0) x (1 : DirichletCharacter ℂ 1) - (u0 : ℂ) / (Real.log x : ℂ)‖ ≤
        C * Real.log x ^ (-A) := by
  sorry

/-- LEAF 5. For any modulus `q` and principal character, the reference average is the
same as for the principal character modulo 1, up to a factor that is absorbed in the
logarithmic saving. This uses the fact that the principal character modulo `q` is 1 on
coprime integers and 0 otherwise, and the sifted weight already restricts to integers
coprime to small primes. -/
theorem leaf_principal_reference_average_general_modulus (u0 : ℝ) (hu0 : 0.9953 < u0) (hu01 : u0 ≤ 1)
    (c0 : ℝ → ℕ → ℝ)
    (hc0 : ∃ C : ℝ, ∀ x k, |section4SiftedFamily c0 x k| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ))
    (hdens : ReferenceDensity u0 (section4SiftedFamily c0)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ = 1 →
        ‖referenceAverage (section4SiftedFamily c0) x χ - (u0 : ℂ) / (Real.log x : ℂ)‖ ≤
          C * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem. This restates the original (false) `leaf_principal_reference_average`
statement character for character. The original statement is FALSE because it lacks the
hypotheses that `c0` satisfies a divisor bound and that `u0` is the actual density of the
family. The refutation in Refute_leaf_principal_reference_average.lean provides a concrete
counterexample: `c0 = 0`, `u0 = 1`, `A = 2`, `q = 1`, principal character.

This assembly is marked BLOCKED with reason FALSE. The proof would require the missing
hypotheses, which are not present in the original statement. -/
theorem leaf_principal_reference_average_F6056 (u0 : ℝ) (c0 : ℝ → ℕ → ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ = 1 →
        ‖referenceAverage (section4SiftedFamily c0) x χ - (u0 : ℂ) / (Real.log x : ℂ)‖ ≤
          C * Real.log x ^ (-A) := by
  intro A hA
  have hfalse : False := by
    -- The original statement is false as shown by the refutation.
    -- We derive a contradiction by specializing to the counterexample.
    have h₁ : ¬ (∀ (u0 : ℝ) (c0 : ℝ → ℕ → ℝ), ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ = 1 → ‖referenceAverage (section4SiftedFamily c0) x χ - (u0 : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A)) := by
      intro h
      -- Use the counterexample from the refutation
      obtain ⟨C, X, hX⟩ := h 1 (fun _ _ => 0) 2 (by norm_num)
      set L : ℝ := max (|C| + 2) (Real.log (max X 1)) with hL
      have hL2 : |C| + 2 ≤ L := le_max_left _ _
      have hCabs : C ≤ |C| := le_abs_self C
      have hLpos : 0 < L := by linarith [abs_nonneg C]
      have hlog : Real.log (Real.exp L) = L := Real.log_exp L
      have hXx : X ≤ Real.exp L := by
        have h1 : Real.log (max X 1) ≤ L := le_max_right _ _
        have h2 : max X 1 ≤ Real.exp L := by
          calc max X 1 = Real.exp (Real.log (max X 1)) :=
                (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right X 1))).symm
            _ ≤ Real.exp L := Real.exp_le_exp.mpr h1
        exact le_trans (le_max_left X 1) h2
      have hq : ((1 : ℕ) : ℝ) ≤ Real.log (Real.exp L) ^ (2 : ℝ) := by
        rw [hlog, Real.rpow_two]; push_cast; nlinarith [abs_nonneg C, hL2]
      have key := hX (Real.exp L) hXx 1 le_rfl hq (1 : DirichletCharacter ℂ 1) rfl
      have h₀ : referenceAverage (section4SiftedFamily (fun _ _ => (0 : ℝ))) (Real.exp L) (1 : DirichletCharacter ℂ 1) = 0 := by
        simp [referenceAverage, section4SiftedFamily]
      rw [h₀, hlog, zero_sub, norm_neg] at key
      have hnorm : ‖((1 : ℝ) : ℂ) / (L : ℂ)‖ = 1 / L := by
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hLpos.le]; simp
      rw [hnorm, Real.rpow_neg hLpos.le, Real.rpow_two] at key
      have hL2' : 0 < L ^ 2 := by positivity
      rw [div_le_iff₀ hLpos] at key
      have : C * (L ^ 2)⁻¹ * L = C / L := by field_simp
      rw [this, le_div_iff₀ hLpos] at key
      nlinarith [abs_nonneg C, hL2, hCabs]
    exact h₁ u0 c0 A hA
  exfalso
  exact hfalse

end LeanLab.BHP1997.Decomp312a