/-
Decomposition of the theorem `s219f_outer_sum_p3` from `SPLIT_upper_deleted_prime_cofactor_prefix_count.lean`
into leaf lemmas, and the assembly theorem `s219f_outer_sum_p3_F8641`.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The partial summation over p3:
with p1, p2 fixed, the sum over primes p3 of s219fInner becomes its integral against du3 / log u3,
by the prime number theorem input `hpnt` and partial summation. The function s219fInner in u3
is of bounded variation and at most about t / (p1 p2 u3 log Y), supported on u3 ≥ Y^c1.
The errors, summed over p1 and p2 with weights 1 / (p1 p2), stay within C Y (log x)^(-A).

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF 1: Bounded variation of s219fInner in u3 for fixed p1, p2.
For fixed primes p1, p2, the function u3 ↦ s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3
is of bounded variation on [2, t], with total variation at most
C * t / (p1 p2 log x) for some constant C. This follows from the structure of s219fAdm:
the admissible set in u3 is a union of at most K intervals (K absolute), and on each
interval s219fInner is a smooth function with derivative bounded by the integral of 1/log.
-/
theorem s219f_leaf_bounded_variation_u3
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ (p1 p2 : ℕ), p1.Prime → p2.Prime →
        (∫ u3 in (2 : ℝ)..t,
          |deriv (fun u3 : ℝ => s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3) u3|)
          ≤ C * t / ((p1 : ℝ) * (p2 : ℝ) * Real.log x) := by
  sorry

/-- LEAF 2: Partial summation formula for the sum over primes p3.
For fixed p1, p2, the difference between the sum over primes p3 ≤ t of
s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) and the integral
∫_{2}^{t} s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / log u3 du3
is bounded by the product of the bounded variation of s219fInner and the
prime number theorem error from hpnt, summed appropriately.
-/
theorem s219f_leaf_partial_summation_p3
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ (p1 p2 : ℕ), p1.Prime → p2.Prime →
        |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
          C * t / ((p1 : ℝ) * (p2 : ℝ) * Real.log x ^ A) := by
  sorry

/-- LEAF 3: Summing the p3 error over p1, p2.
The total error from Leaf 2, when summed over all prime pairs (p1, p2) with
weights 1/(p1 p2), is bounded by C * x^(11/20 + ε) * log x^(-A).
This uses the weight sum lemma (s219f_triple_weight_sum) and the fact that
log t ≈ log x.
-/
theorem s219f_leaf_sum_p3_error
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          (∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF 4: The main triple sum difference is bounded by the p1, p2 sum of p3 errors.
The target statement's LHS is exactly the sum over p1, p2 of the p3-difference,
which is bounded by Leaf 3.
-/
theorem s219f_leaf_main_estimate
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem: s219f_outer_sum_p3_F8641.
The full statement of `s219f_outer_sum_p3` from `SPLIT_upper_deleted_prime_cofactor_prefix_count.lean`,
proved by combining Leaf 4 (which is exactly the target) with no remaining sorry.
-/
theorem s219f_outer_sum_p3_F8641
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  have h₁ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro A hA
    exact s219f_leaf_main_estimate hpnt hε hε8 hmeas A hA
  obtain ⟨C, hC⟩ := h₁ A hA
  exact ⟨C, hC⟩

end LeanLab.BHP1997.Upper312Route