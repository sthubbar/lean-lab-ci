/-
SPLIT of mellin_log_expansion519 for FREE-cursor task7098.
The sealed identity says the damped character prime series, minus the Mellin
integral of the principal logarithm of a nonprincipal L-function on the vertical
line, equals the negative of the damped prime power tail of exponent at least two.
Four leaves carry the four steps: the logarithm equals the prime power series,
the integral passes through that series, one prime power inverts to a damped
exponential, and the exponent one terms split off the tail.
The assembly chains those leaves and contains no sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_grh_mellin_transfer519

namespace LeanLab.Linnik1951.Task519

open MeasureTheory Filter Finset

/-! ### Prime power terms on the line and in the exponential series -/

/-- Dirichlet coefficient of one prime power on the Mellin line. -/
noncomputable def seriesTermF7098 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (t : ℝ) (p : Nat.Primes) (m : ℕ) : ℂ :=
  ((m : ℂ) + 1)⁻¹ * χ ((p : ℕ) ^ (m + 1)) *
    ((Nat.cast ((p : ℕ) ^ (m + 1)) : ℂ) ^ (-(mellinLine519 N t)))

/-- Damped oscillating term of one prime power, exponent `m + 1`. -/
noncomputable def fullTermF7098 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (α : ℝ) (p : Nat.Primes) (m : ℕ) : ℂ :=
  ((m : ℂ) + 1)⁻¹ * χ ((p : ℕ) ^ (m + 1)) *
    (Real.exp (-(((p : ℕ) : ℝ) ^ (m + 1) / (N : ℝ))) : ℂ) *
      Complex.exp ((-(2 * Real.pi * α * (((p : ℕ) : ℝ) ^ (m + 1))) : ℝ) *
        Complex.I)

/-- Damped oscillating tail term, exponent `k + 2`, as in the sealed identity. -/
noncomputable def tailTermF7098 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (α : ℝ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  (((k : ℂ) + 2)⁻¹ * χ ((p : ℕ) ^ (k + 2)) *
    (Real.exp (-(((p : ℕ) : ℝ) ^ (k + 2) / (N : ℝ))) : ℂ) *
      Complex.exp ((-(2 * Real.pi * α * (((p : ℕ) : ℝ) ^ (k + 2))) : ℝ) *
        Complex.I))

/-- The Mellin integral depends only on the pointwise values of its coefficient. -/
lemma mellinU519_coeff_congr_F7098 {N : ℕ} {α : ℝ} {M₁ M₂ : ℝ → ℂ}
    (h : ∀ t : ℝ, M₁ t = M₂ t) :
    mellinU519 N M₁ α = mellinU519 N M₂ α := by
  rw [funext h]

/-- LEAF. Step one of the expansion. Under the zero hypothesis, at every real
height, the principal logarithm of the L-function of a nonprincipal character,
evaluated on the vertical Mellin line, equals the sum over primes and over
exponents of the character at that prime power, divided by the exponent, times
the prime power raised to the power minus the line point. This is one identity
in the height. It uses no Mellin integral and no character prime series. -/
theorem leaf_F7098_log_eq_series (hG : LeanLab.DERZ1997.GRH) (N : ℕ) (hN : 2 ≤ N)
    (q : ℕ) [NeZero q] (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∀ t : ℝ, Complex.log (DirichletCharacter.LFunction χ (mellinLine519 N t)) =
      ∑' p : Nat.Primes, ∑' m : ℕ, seriesTermF7098 χ N t p m := by
  sorry

/-- LEAF. Step two of the expansion. The Mellin integral of the double sum of
prime power coefficients equals the double sum of the character weight times the
Mellin integral of that single prime power. This is one identity. It uses no
logarithm and no exponential damping. -/
theorem leaf_F7098_mellin_swap {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
    mellinU519 N (fun t : ℝ => ∑' p : Nat.Primes, ∑' m : ℕ,
        seriesTermF7098 χ N t p m) α =
      ∑' p : Nat.Primes, ∑' m : ℕ,
        ((m : ℂ) + 1)⁻¹ * χ ((p : ℕ) ^ (m + 1)) *
          mellinU519 N (fun t : ℝ =>
            ((Nat.cast ((p : ℕ) ^ (m + 1)) : ℂ) ^ (-(mellinLine519 N t)))) α := by
  sorry

/-- LEAF. Step three of the expansion. For one positive integer, the Mellin
integral of that integer raised to the power minus the line point equals the
damped complex exponential at the same integer. This is one identity. It uses
no character, no sum over primes and no logarithm. -/
theorem leaf_F7098_one_power (N : ℕ) (hN : 2 ≤ N) (α : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    mellinU519 N (fun t : ℝ => (n : ℂ) ^ (-(mellinLine519 N t))) α =
      (Real.exp (-((n : ℝ) / (N : ℝ))) : ℂ) *
        Complex.exp ((-(2 * Real.pi * α * (n : ℝ)) : ℝ) * Complex.I) := by
  sorry

/-- The interchange leaf and the single power leaf give the damped prime power series. -/
theorem series_mellin_eq_full_F7098 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
    mellinU519 N (fun t : ℝ => ∑' p : Nat.Primes, ∑' m : ℕ,
        seriesTermF7098 χ N t p m) α =
      ∑' p : Nat.Primes, ∑' m : ℕ, fullTermF7098 χ N α p m := by
  rw [leaf_F7098_mellin_swap χ N hN α]
  refine tsum_congr fun p => tsum_congr fun m => ?_
  have hn : 1 ≤ (p : ℕ) ^ (m + 1) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
  have hpow := leaf_F7098_one_power N hN α ((p : ℕ) ^ (m + 1)) hn
  have hmul := congrArg
    (fun z : ℂ => ((m : ℂ) + 1)⁻¹ * χ ((p : ℕ) ^ (m + 1)) * z) hpow
  rw [hmul, Nat.cast_pow]
  unfold fullTermF7098
  ring

/-- LEAF. Step four of the expansion. Subtracting the full damped prime power
series from the character prime series leaves the negative of the tail whose
exponents are at least two. This is one identity. It uses no Mellin integral,
no logarithm and no zero hypothesis. -/
theorem leaf_F7098_exponent_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (α : ℝ) :
    characterPrime519 χ N α -
        ∑' p : Nat.Primes, ∑' m : ℕ, fullTermF7098 χ N α p m =
      -∑' p : Nat.Primes, ∑' k : ℕ, tailTermF7098 χ N α p k := by
  sorry

-- Reindex check. At prime 2 the exponent 0 + 1 is the character term, and
-- 0 + 2 equals (0 + 1) + 1, the first tail exponent. Evaluation gives (2, 4, 4).
#eval ((2 : ℕ) ^ (0 + 1), (2 : ℕ) ^ ((0 + 1) + 1), (2 : ℕ) ^ (0 + 2))

/-- Assembly of mellin_log_expansion519 for FREE-cursor task7098. The statement
after the name is the sealed target. The proof is the logarithm leaf, the
series integral, and the exponent split. No sorry. -/
theorem mellin_log_expansion519_F7098 (hG : LeanLab.DERZ1997.GRH) : ∀ N : ℕ, 2 ≤ N → ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ α : ℝ, characterPrime519 χ N α - mellinU519 N (fun t : ℝ => Complex.log (DirichletCharacter.LFunction χ (mellinLine519 N t))) α = -∑' p : Nat.Primes, ∑' k : ℕ, (((k : ℂ) + 2)⁻¹ * χ ((p : ℕ) ^ (k + 2)) * (Real.exp (-(((p : ℕ) : ℝ) ^ (k + 2) / (N : ℝ))) : ℂ) * Complex.exp ((-(2 * Real.pi * α * (((p : ℕ) : ℝ) ^ (k + 2))) : ℝ) * Complex.I)) := by
  intro N hN q _inst hq χ hχ α
  rw [mellinU519_coeff_congr_F7098
    (leaf_F7098_log_eq_series hG N hN q hq χ hχ)]
  rw [series_mellin_eq_full_F7098 χ N hN α]
  have hsplit := leaf_F7098_exponent_split χ N α
  unfold tailTermF7098 at hsplit
  exact hsplit

end LeanLab.Linnik1951.Task519
