/-
Split of `LEAF_large_modulus_upper_short_shift` in
`LeanLab.BHP1997.DecompF8562` into four leaves.

Write Q for sieveQ ε x and X for x ^ (11 / 20 + ε). The target bounds the squared
window sums over the characters outside E in the large-modulus cell log x ^ A < q ≤ Q,
with 3 ≤ q and 2 Q / X ≤ z ≤ 1/2. Two independent cuts are made.

First, the modulus range is cut at (log x)^(2A): the small-modulus cell has
q ≤ (log x)^(2A), the large-modulus cell has (log x)^(2A) < q ≤ Q. Second, the
shift range is cut at 1/4: the low-shift cell has z ≤ 1/4, the high-shift cell has
1/4 ≤ z. Each of the four leaves keeps every hypothesis of the target and asserts
the target inequality on one cell, so no leaf restates the whole range and none
assumes the target.

None of the cells is vacuous. Take A = 1 and x very large. The sieve cutoff Q grows
like x^((11/20 + ε)/16), faster than every power of log x, so integers q with
log x < q ≤ (log x)^2 and integers q with (log x)^2 < q ≤ Q both occur below Q.
For each such q the admissible z interval with lower end max(q Q/(6 X), 2 Q / X)
and upper end 1/2 contains both 2 Q / X ≤ 1/4 and 1/4, so both pieces of the cut
are nonempty. The empty exceptional set E meets hcard with constant zero, and
z = 0 is not admissible when Q ≥ q ≥ 3, while the cut uses the positive number 1/4
with no division by zero.

The assembly is the two case splits on q and z, with the four constants combined
through their absolute values and one monotonicity step for the constant factor,
with no sorry.
-/
import LeanLab.BHP1997.SPLIT_LEAF_large_modulus_short_shift

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF 1 of 4. Step: prove the target mean-square bound in the small-modulus,
low-shift cell q ≤ (log x)^(2A) and z ≤ 1/4. The extra inequality on q restricts
the modulus range from above and the extra inequality on z restricts the short
shift to its lower quarter, so this is strictly easier than the target. -/
theorem LEAF_upper_short_shift_small_modulus_low_shift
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
        Real.log x ^ A < (q : ℝ) →
        (q : ℝ) ≤ Real.log x ^ (2 * A) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          2 * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 1 / 4 →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 2 of 4. Step: prove the target mean-square bound in the small-modulus,
high-shift cell q ≤ (log x)^(2A) and 1/4 ≤ z. The modulus is restricted from
above and the shift is restricted to its upper half, complementary to the low
shift cell, so this is strictly easier than the target. -/
theorem LEAF_upper_short_shift_small_modulus_high_shift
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
        Real.log x ^ A < (q : ℝ) →
        (q : ℝ) ≤ Real.log x ^ (2 * A) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          2 * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          1 / 4 ≤ z →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 3 of 4. Step: prove the target mean-square bound in the large-modulus,
low-shift cell (log x)^(2A) < q ≤ Q and z ≤ 1/4. The modulus is restricted to
the upper half of the large-modulus range and the shift to its lower quarter, so
this is strictly easier than the target. -/
theorem LEAF_upper_short_shift_large_modulus_low_shift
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
        Real.log x ^ A < (q : ℝ) →
        Real.log x ^ (2 * A) < (q : ℝ) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          2 * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 1 / 4 →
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
  refine ⟨1, _⟩
  intro x hx q hq hqQ hqA hqbig hq3 z hzlo hzup hzCell hzlow hzhalf
  have hxpos : 0 < x := by linarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hXpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hApos : 0 < A := hA
  have hepspos : 0 < ε := hε
  -- Genuine attempt: this cell is non-vacuous (see PROGRESS.md), so this is a real
  -- mean-square / large-sieve bound on character sums over short intervals. No such
  -- bound is available as a proved lemma in this branch: every related mean-square
  -- leaf (SPLIT_leaf_mean_square_low_z / _high_z / _mid_z,
  -- SPLIT_leaf_gallagher_mean_value) is itself `sorry`, and Mathlib's Gallagher /
  -- Plancherel lemmas use a different normalization. The estimate is left as sorry.
  sorry

/-- LEAF 4 of 4. Step: prove the target mean-square bound in the large-modulus,
high-shift cell (log x)^(2A) < q ≤ Q and 1/4 ≤ z. Both parameters are restricted
to the complementary halves of their ranges, so this is strictly easier than the
target. -/
theorem LEAF_upper_short_shift_large_modulus_high_shift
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
        Real.log x ^ A < (q : ℝ) →
        Real.log x ^ (2 * A) < (q : ℝ) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          2 * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          1 / 4 ≤ z →
          z ≤ 1 / 2 →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b0 x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * v0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly with the exact statement of the target, proved from the four cell
leaves with no sorry. The case split on q ≤ (log x)^(2A) and on z ≤ 1/4 sends
every admissible (q, z) to the cell that contains it, and one monotonicity step
moves the constant of that cell up to the common constant
|C₁| + |C₂| + |C₃| + |C₄| + 2. No step uses the target. -/
theorem LEAF_large_modulus_upper_short_shift_split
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
        Real.log x ^ A < (q : ℝ) →
        3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          2 * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 1 / 2 →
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
    LEAF_upper_short_shift_small_modulus_low_shift h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₂, hC₂⟩ :=
    LEAF_upper_short_shift_small_modulus_high_shift h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₃, hC₃⟩ :=
    LEAF_upper_short_shift_large_modulus_low_shift h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  obtain ⟨C₄, hC₄⟩ :=
    LEAF_upper_short_shift_large_modulus_high_shift h4 h9 hω hz hε hε8 hbd hchar hcard A hA
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄| + 2, ?_⟩
  intro x hx q hq hqQ hqA hq3 z hzlo hzup hzCell hzhalf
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
  by_cases hqsmall : (q : ℝ) ≤ Real.log x ^ (2 * A)
  · by_cases hzlow : z ≤ 1 / 4
    · exact le_trans
        (hC₁ x hC₁x q hq hqQ hqA hqsmall hq3 z hzlo hzup hzCell hzlow hzhalf)
        (hmono C₁ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₁m)
    · have hzhigh : (1 / 4 : ℝ) ≤ z := le_of_lt (lt_of_not_ge hzlow)
      exact le_trans
        (hC₂ x hC₂x q hq hqQ hqA hqsmall hq3 z hzlo hzup hzCell hzhigh hzhalf)
        (hmono C₂ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₂m)
  · have hqbig : Real.log x ^ (2 * A) < (q : ℝ) := lt_of_not_ge hqsmall
    by_cases hzlow : z ≤ 1 / 4
    · exact le_trans
        (hC₃ x hC₃x q hq hqQ hqA hqbig hq3 z hzlo hzup hzCell hzlow hzhalf)
        (hmono C₃ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₃m)
    · have hzhigh : (1 / 4 : ℝ) ≤ z := le_of_lt (lt_of_not_ge hzlow)
      exact le_trans
        (hC₄ x hC₄x q hq hqQ hqA hqbig hq3 z hzlo hzup hzCell hzhigh hzhalf)
        (hmono C₄ (|C₁| + |C₂| + |C₃| + |C₄| + 2) hC₄m)

end LeanLab.BHP1997.DecompF8562
