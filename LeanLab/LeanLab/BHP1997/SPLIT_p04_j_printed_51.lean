/-
Split of the sealed statement p04_j_printed_51 into four smaller leaves:
the convolution identity for the coefficient, the divisor growth bound for the
prime-pair counting function, the divisor growth bound for the coefficient,
and the display 5.1 estimate for a general coefficient given as a displayed
convolution sum with a divisor bounded factor.
The assembly theorem p04_j_printed_51_split has the exact target statement and
is proved from the four leaves without using the target theorem. New file, no
new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleJ

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1. The coefficient is the double sum over ordered prime pairs, and
grouping the pairs by their product rewrites it as a displayed convolution sum
against the prime-pair counting function; this is the identity needed before the
display 5.1 estimate applies. -/
theorem p04_j_upper_convolution_j5k2w {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperJ ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  sorry

/-- LEAF: Step 2. The prime-pair counting function counts the factorisations of n
into two primes above the cutoffs, so it is at most the number of prime factors
of n, which is at most the number of divisors of n squared, giving the divisor
growth bound with exponent two and constant one. -/
theorem p04_j_pair_count_divisor_bound_j5k2w (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (n : ℕ),
      |((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)| ≤
        C * ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  sorry

/-- LEAF: Step 3. The coefficient is a double sum of sifting indicators, each at
most one in absolute value, over at most as many prime pairs as the square of the
divisor count of k, so its absolute value is at most the square of the divisor
count, giving the divisor growth bound with exponent two. -/
theorem p04_j_divisor_bound_j5k2w (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |upperJ ε (x ^ (11 / 20 + ε)) k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  sorry

/-- LEAF: Step 4. The display 5.1 estimate for a coefficient given as a displayed
convolution sum with a divisor bounded factor, producing the exceptional family
with its cardinality bound and the weighted horizontal integral estimate for every
pair of logarithms; this is the analytic input that consumes the identity of Step 1. -/
theorem p04_j_lemma34_51_j5k2w (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a b : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hrep : ∀ x : ℝ, 2 ≤ x ^ (11 / 20 + ε) → ∀ k ∈ rightInterval ε x,
      b x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

-- Step 5. Assemble: apply the display 5.1 estimate for convolution-form coefficients
-- to the j coefficient through the identity of Step 1, with the prime-pair counting
-- function bounded by Step 2 and the coefficient bounded by Step 3.
theorem p04_j_printed_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperJ ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := p04_j_lemma34_51_j5k2w h4 h9 hε hε8
    (fun x n => ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ))
    (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2)
    (p04_j_pair_count_divisor_bound_j5k2w ε)
    (p04_j_divisor_bound_j5k2w ε)
    (fun x hx k hk => p04_j_upper_convolution_j5k2w hε8 x hx k hk)
  exact ⟨E, hE⟩

end LeanLab.BHP1997.DecompC165d
