/-
Split of `LEAF_prefix_applicable_small_modulus_high_shift` in
`LeanLab.BHP1997.SPLIT_LEAF_prefix_applicable_modulus_short_shift` into four leaves.

Write Q for sieveQ ε x and X for x ^ (11 / 20 + ε). The target bounds the squared
window sums over the characters outside E in the small-modulus, high-shift cell
q <= (log x)^(A / 2) and q Q / X <= z, with 3 <= q and z <= 1 / 2. Two independent
cuts are made.

First, the modulus range is cut at (log x)^(A / 4): the lower-modulus cell has
q <= (log x)^(A / 4), the upper-modulus cell has (log x)^(A / 4) < q <= (log x)^(A / 2).
Second, the shift range is cut at twice the window scale 2 q Q / X: the lower band
has z <= 2 q Q / X, the upper band has 2 q Q / X <= z. Each of the four leaves
keeps every hypothesis of the target and asserts the target inequality on one
cell, so no leaf restates the whole range and none assumes the target.

None of the cells is vacuous. Take A = 1 and x large. The sieve cutoff Q grows
faster than every power of log x, so integers q with 3 <= q <= (log x)^(A / 4)
and with (log x)^(A / 4) < q <= (log x)^(A / 2) both occur below Q. For each such
q the admissible z interval [q Q / X, 6 q Q / X] meets both bands: z = (3 / 2) q Q / X
lies in the lower band and z = 2 q Q / X lies in the upper band, and both are below
1 / 2 for large x. The empty exceptional set E satisfies hcard with constant zero,
and the division defining the cut is by X > 0 for x >= 2.

The assembly is the two case splits on q <= (log x)^(A / 4) and on z <= 2 q Q / X,
with the four constants combined through their absolute values and one monotonicity
step for the constant factor, with no sorry.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_applicable_modulus_short_shift

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF 1 of 4. Step: prove the target mean-square bound in the lower-modulus,
lower-band cell q <= (log x)^(A / 4) and z <= 2 q sieveQ ε x / x^(11/20+ε). The extra
inequalities restrict the modulus to the lower part of the small-modulus range and
the shift to the lower part of the admissible high-shift range, so this cell is
strictly smaller than the target. -/
theorem LEAF_prefix_applicable_small_modulus_high_shift_mod_low_z_low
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
        (q : ℝ) ≤ Real.log x ^ A →
        (q : ℝ) ≤ Real.log x ^ (A / 2) →
        (q : ℝ) ≤ Real.log x ^ (A / 4) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 2 of 4. Step: prove the target mean-square bound in the lower-modulus,
upper-band cell q <= (log x)^(A / 4) and 2 q sieveQ ε x / x^(11/20+ε) <= z. The extra
inequalities restrict the modulus to the lower part of the small-modulus range and
the shift to the upper part of the admissible high-shift range, so this cell is
strictly smaller than the target. -/
theorem LEAF_prefix_applicable_small_modulus_high_shift_mod_low_z_high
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
        (q : ℝ) ≤ Real.log x ^ A →
        (q : ℝ) ≤ Real.log x ^ (A / 2) →
        (q : ℝ) ≤ Real.log x ^ (A / 4) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 3 of 4. Step: prove the target mean-square bound in the upper-modulus,
lower-band cell (log x)^(A / 4) < q <= (log x)^(A / 2) and
z <= 2 q sieveQ ε x / x^(11/20+ε). The extra inequalities restrict the modulus to
the upper part of the small-modulus range and the shift to the lower part of the
admissible high-shift range, so this cell is strictly smaller than the target. -/
theorem LEAF_prefix_applicable_small_modulus_high_shift_mod_high_z_low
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
        (q : ℝ) ≤ Real.log x ^ A →
        (q : ℝ) ≤ Real.log x ^ (A / 2) →
        Real.log x ^ (A / 4) < (q : ℝ) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 4 of 4. Step: prove the target mean-square bound in the upper-modulus,
upper-band cell (log x)^(A / 4) < q <= (log x)^(A / 2) and
2 q sieveQ ε x / x^(11/20+ε) <= z. The extra inequalities restrict the modulus to
the upper part of the small-modulus range and the shift to the upper part of the
admissible high-shift range, so this cell is strictly smaller than the target. -/
theorem LEAF_prefix_applicable_small_modulus_high_shift_mod_high_z_high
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
        (q : ℝ) ≤ Real.log x ^ A →
        (q : ℝ) ≤ Real.log x ^ (A / 2) →
        Real.log x ^ (A / 4) < (q : ℝ) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly with the exact statement of the target small-modulus, high-shift
cell, proved from the four cell leaves with no sorry. The case split on
q <= (log x)^(A / 4) and on z <= 2 q sieveQ ε x / x^(11/20+ε) sends every admissible
(q, z) to the cell that contains it, and one monotonicity step moves the constant
of that cell up to the common constant |C1| + |C2| + |C3| + |C4| + 2. No step uses
the target. -/
theorem LEAF_prefix_applicable_small_modulus_high_shift_split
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
        (q : ℝ) ≤ Real.log x ^ A →
        (q : ℝ) ≤ Real.log x ^ (A / 2) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          z ≤ 1 / 2 →
          ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A)  := by
  intro A hA
  obtain ⟨C₁, hC₁⟩ :=
    LEAF_prefix_applicable_small_modulus_high_shift_mod_low_z_low h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₂, hC₂⟩ :=
    LEAF_prefix_applicable_small_modulus_high_shift_mod_low_z_high h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₃, hC₃⟩ :=
    LEAF_prefix_applicable_small_modulus_high_shift_mod_high_z_low h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₄, hC₄⟩ :=
    LEAF_prefix_applicable_small_modulus_high_shift_mod_high_z_high h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄| + 2, ?_⟩
  intro x hx q hq hqQ hqA hqsmall hq3 z hzlo hzup hzhalf hzlow
  have hC₁x : C₁ ≤ x := by
    linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂x : C₂ ≤ x := by
    linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have hC₃x : C₃ ≤ x := by
    linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have hC₄x : C₄ ≤ x := by
    linarith [le_abs_self C₄, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hx2 : (2 : ℝ) ≤ x := by
    linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hC₁m : C₁ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 2 := by
    linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂m : C₂ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 2 := by
    linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have hC₃m : C₃ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 2 := by
    linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have hC₄m : C₄ ≤ |C₁| + |C₂| + |C₃| + |C₄| + 2 := by
    linarith [le_abs_self C₄, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hK2 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hL2 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hG2 : (0 : ℝ) ≤ Real.log x ^ (-A) := le_of_lt (Real.rpow_pos_of_pos hlogx _)
  have hmono : ∀ C C' : ℝ, C ≤ C' →
      C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        C' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by
    intro C C' hCC'
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hK2) hL2) hG2
  by_cases hqmid : (q : ℝ) ≤ Real.log x ^ (A / 4)
  · by_cases hzmid : z ≤ 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε)
    · exact le_trans
        (hC₁ x hC₁x q hq hqQ hqA hqsmall hqmid hq3 z hzlo hzup hzhalf hzlow hzmid)
        (hmono C₁ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₁m)
    · have hzmid' : 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z :=
        le_of_lt (lt_of_not_ge hzmid)
      exact le_trans
        (hC₂ x hC₂x q hq hqQ hqA hqsmall hqmid hq3 z hzlo hzup hzhalf hzlow hzmid')
        (hmono C₂ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₂m)
  · have hqtop : Real.log x ^ (A / 4) < (q : ℝ) := lt_of_not_ge hqmid
    by_cases hzmid : z ≤ 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε)
    · exact le_trans
        (hC₃ x hC₃x q hq hqQ hqA hqsmall hqtop hq3 z hzlo hzup hzhalf hzlow hzmid)
        (hmono C₃ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₃m)
    · have hzmid' : 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z :=
        le_of_lt (lt_of_not_ge hzmid)
      exact le_trans
        (hC₄ x hC₄x q hq hqQ hqA hqsmall hqtop hq3 z hzlo hzup hzhalf hzlow hzmid')
        (hmono C₄ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₄m)

end LeanLab.BHP1997.DecompF8562
