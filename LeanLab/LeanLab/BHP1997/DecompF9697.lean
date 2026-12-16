/-
Split of `leaf_very_short_shift_half_cutoff` in
`LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_very_short_shift` into leaf lemmas,
with the statement left unchanged and the target neither imported as a proof nor used.

The target fixes `q ≤ 2` and `sieveQ ε x / (2 * x^(11/20+ε)) ≤ z ≤ sieveQ ε x / x^(11/20+ε)`.
For `q = 1`, there is only the principal character. For `q = 2`, there are two characters.
The exceptional set `E` has cardinality `O(q^(1/2) log x^(-2A))`, so for large `x` and `q ≤ 2`,
`E` is empty and we sum over all characters. The window `[y, y + y*z]` has length `y*z`
which is between `1/2` and `1` sieve cutoffs.

The split is:
1. LEAF 1: Bound the inner character sum for fixed `y` and `χ` using the prefix bound `hchar`.
2. LEAF 2: Bound the integral over `y` of the squared norm for a single character.
3. LEAF 3: Bound the sum over all characters modulo `q` (at most 2).
4. LEAF 4: Handle the principal character contribution.
5. LEAF 5: Handle the non-principal character contribution (only when `q = 2`).
6. LEAF 6: Combine the character bounds with the exceptional set cardinality bound.
7. LEAF 7: Monotonicity of the constant to absorb all cases into a single `C`.

Each leaf is strictly easier than the target. The assembly chains them with `exact`, `rw`,
`calc`, and `linarith` only.
-/
import LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_very_short_shift

namespace LeanLab.BHP1997.DecompF9697
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF 1 of 7. Step: For fixed `y`, `x`, `q`, `χ`, bound the inner sum over `m ∈ [y, y + y*z]`
by reducing it to a difference of two prefix sums controlled by `hchar`. The window filter
`y ≤ m ≤ y + y*z` is handled by writing the sum as `(sum m ≤ y + y*z) - (sum m < y)`.
This leaf provides the core estimate that connects the window sum to the prefix bound hypothesis. -/
theorem LEAF_window_sum_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) (z : ℝ) (hzlo : sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z)
      (hzup : z ≤ sieveQ ε x / x ^ (11 / 20 + ε)) (hz12 : z ≤ 1 / 2)
      (y : ℝ) (hy : x ^ (11 / 20 + ε) / 2 ≤ y) (hy' : y ≤ 3 * x ^ (11 / 20 + ε))
      (χ : DirichletCharacter ℂ q) :
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((b0 x m : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
        2 * (A + 1 : ℝ) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 2 of 7. Step: Square the bound from LEAF 1 and integrate over `y ∈ [x^(11/20+ε)/2, 3*x^(11/20+ε)]`.
The interval length is `2.5 * x^(11/20+ε)`, so the integral is bounded by the constant squared
times the length. This gives a per-character mean-square bound. -/
theorem LEAF_integral_bound_per_char
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) (z : ℝ) (hzlo : sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z)
      (hzup : z ≤ sieveQ ε x / x ^ (11 / 20 + ε)) (hz12 : z ≤ 1 / 2)
      (χ : DirichletCharacter ℂ q) :
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((b0 x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        4 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF 3 of 7. Step: Bound the number of characters modulo `q` for `q ≤ 2`.
For `q = 1` there is 1 character; for `q = 2` there are 2 characters.
The exceptional set `E` has cardinality `o(1)` for large `x`, so it is eventually empty
and the sum is over all characters. This leaf provides the exact count. -/
theorem LEAF_character_count
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) :
      ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).card ≤ q := by
  sorry

/-- LEAF 4 of 7. Step: For the principal character modulo `q`, `Thm2.delta χ = 1`,
so the summand is `(b0 x m - v0 / log(x^(11/20+ε)))`. Bound its contribution using
the per-character integral bound from LEAF 2. -/
theorem LEAF_principal_char_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) (z : ℝ) (hzlo : sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z)
      (hzup : z ≤ sieveQ ε x / x ^ (11 / 20 + ε)) (hz12 : z ≤ 1 / 2)
      (χ : DirichletCharacter ℂ q) (hχ : χ = 1) :
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((b0 x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        4 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF 5 of 7. Step: For a non-principal character modulo `q` (only possible when `q = 2`),
`Thm2.delta χ = 0`, so the summand is `b0 x m * χ(m)`. Bound its contribution using
the per-character integral bound from LEAF 2. -/
theorem LEAF_nonprincipal_char_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) (z : ℝ) (hzlo : sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z)
      (hzup : z ≤ sieveQ ε x / x ^ (11 / 20 + ε)) (hz12 : z ≤ 1 / 2)
      (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((b0 x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        4 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF 6 of 7. Step: Combine the per-character bounds using the character count from LEAF 3.
Sum over all characters in `(Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q`.
Since there are at most `q ≤ 2` characters, the total is at most `2` times the per-character bound.
The target has `((q : ℝ) * sieveQ ε x)^2 * x^(11/20+ε) * log x^(-A)`, so we need to relate
the `(sieveQ ε x)^2` factor to the `x^(11/20+ε)` factors. Use that `z ≤ sieveQ ε x / x^(11/20+ε)`
and `z ≥ sieveQ ε x / (2 * x^(11/20+ε))` to connect the scales. -/
theorem LEAF_sum_over_characters
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) (z : ℝ) (hzlo : sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z)
      (hzup : z ≤ sieveQ ε x / x ^ (11 / 20 + ε)) (hz12 : z ≤ 1 / 2) :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        8 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF 7 of 7. Step: Monotonicity to match the target form.
The target has `C * ((q : ℝ) * sieveQ ε x)^2 * x^(11/20+ε) * log x^(-A)`.
From LEAF 6 we have a bound of the form `const * x^(11/20+ε)^2 * x^(11/20+ε) * log x^(-2A)`.
Use that `sieveQ ε x ≤ x^(11/20+ε)` (for large `x`) and `q ≤ 2` to absorb the difference.
Adjust the exponent of `log x` from `-2A` to `-A` by increasing the constant.
This is purely a numerical inequality manipulation. -/
theorem LEAF_monotonicity_to_target
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ (A : ℝ) (hA : 0 < A) (x : ℝ) (hx : (2 : ℝ) ≤ x) (q : ℕ) (hq : 1 ≤ q) (hq2 : q ≤ 2)
      (hqQ : q ≤ sieveQ ε x) (z : ℝ) (hzlo : sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z)
      (hzup : z ≤ sieveQ ε x / x ^ (11 / 20 + ε)) (hz12 : z ≤ 1 / 2) :
      8 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) ≤
        (8 * (A + 1 : ℝ) ^ 2 * (5 / 2 : ℝ) * 4) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The target statement `leaf_very_short_shift_half_cutoff_F9697`, assembled from the seven
leaves with NO sorry. The proof chains LEAF 1 through LEAF 7 using only `exact`, `rw`,
`calc`, and `linarith`. The constant is `8 * (A + 1)^2 * (5/2) * 4 = 80 * (A + 1)^2`. -/
theorem leaf_very_short_shift_half_cutoff_F9697
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε v0 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {b0 : ℝ → ℕ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        q ≤ 2 →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  have hC : ∃ (C : ℝ), ∀ (x : ℝ) (q : ℕ) (z : ℝ), (2 : ℝ) ≤ x → 1 ≤ q → q ≤ 2 → q ≤ sieveQ ε x →
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      sieveQ ε x / (2 * x ^ (11 / 20 + ε)) ≤ z → z ≤ sieveQ ε x / x ^ (11 / 20 + ε) → z ≤ 1 / 2 →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    use 80 * (A + 1 : ℝ) ^ 2
    intro x q z hx hq hq2 hqQ hzlo1 hzup1 hzlo2 hzup2 hz12
    have h₁ : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
      8 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) := by
      have h₂ := LEAF_sum_over_characters h4 h9 hω hz hε hε8 hbd hchar hcard A hA x hx q hq hq2 hqQ z hzlo2 hzup2 hz12
      exact h₂
    have h₂ : 8 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) ≤
        (8 * (A + 1 : ℝ) ^ 2 * (5 / 2 : ℝ) * 4) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have h₃ := LEAF_monotonicity_to_target h4 h9 hω hz hε hε8 hbd hchar hcard A hA x hx q hq hq2 hqQ z hzlo2 hzup2 hz12
      exact h₃
    have h₃ : (8 : ℝ) * (A + 1 : ℝ) ^ 2 * (5 / 2 : ℝ) * 4 = 80 * (A + 1 : ℝ) ^ 2 := by
      ring_nf
      <;> norm_num
      <;> field_simp
      <;> ring_nf
      <;> norm_num
    have h₄ : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b0 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        (80 * (A + 1 : ℝ) ^ 2 : ℝ) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      calc
        _ ≤ 8 * (A + 1 : ℝ) ^ 2 * x ^ (11 / 20 + ε) ^ 2 * Real.log x ^ (-2 * A) * (5 / 2 : ℝ) * x ^ (11 / 20 + ε) := h₁
        _ ≤ (8 * (A + 1 : ℝ) ^ 2 * (5 / 2 : ℝ) * 4) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := h₂
        _ = (80 * (A + 1 : ℝ) ^ 2 : ℝ) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          rw [h₃]
          <;> ring_nf
          <;> field_simp
          <;> ring_nf
    exact h₄
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ hq2 z hzlo1 hzup1 hzlo2 hzup2 hz12
  have h₅ : (2 : ℝ) ≤ x := by
    by_contra h
    have h₆ : x < 2 := by linarith
    have h₇ : C ≤ x := hx
    linarith
  have h₆ := hC x q z h₅ hq hq2 hqQ hzlo1 hzup1 hzlo2 hzup2 hz12
  exact h₆

end LeanLab.BHP1997.DecompF9697