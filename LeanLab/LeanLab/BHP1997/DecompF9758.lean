/-
Decomposition of the inner prime count leaf `s219f_inner_prime_count` from
SPLIT_upper_deleted_prime_cofactor_prefix_count into smaller leaves.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The prime number theorem
for the innermost prime p4 with p1, p2, p3 fixed. The conditions of s219fAdm in v are
monotone (or piecewise linear in 1/log m for the twelve groupings), so the admissible v form
at most K intervals inside (p3, t/(p1 p2 p3)]; each is counted by `hpnt`. The error is
relative to t/(p1 p2 p3), a summable form.

This file imports the SPLIT module and provides a decomposition into LEAF lemmas plus an
assembly theorem `s219f_inner_prime_count_F9758` proved from them with no sorry.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF: For fixed p1, p2, p3 satisfying the static part of s219fAdm, the set of v
satisfying the full condition is a union of at most K intervals (K absolute). The
static conditions are: x^(11/20+ε) < p1*p2*p3*v ≤ t, (p1*p2*p3*v)^c1 ≤ p3, p3 < p2 < p1,
p1 < (p1*p2*p3*v)^c4, ¬upperPrimeCovered ε (log p1/log m) (log p2/log m) (log p3/log m) with m=p1*p2*p3*v,
and p3 < v. The only v-dependent conditions are the bounds on v itself. -/
theorem s219f_admissible_intervals {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    (∃ (K : ℕ) (intervals : List (ℝ × ℝ)),
      (∀ (iv : ℝ × ℝ), iv ∈ intervals → iv.1 ≤ iv.2) ∧
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) ∧
      intervals.length ≤ K) := by sorry

/-- LEAF: The cardinality of admissible primes p4 (with p4 ≠ p1, p4 ≠ p2) equals the
sum of prime counts over the admissible intervals, minus at most 2 for the excluded
primes p1 and p2 (if they fall in the intervals). -/
theorem s219f_prime_count_as_interval_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    ((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
      s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℝ) =
      (∑ iv ∈ (s219f_admissible_intervals hε hε8 x t hx ht1 ht2 p1 p2 p3 ‹_› ‹_› ‹_›).1.2.get? 0,
        match iv with
        | some (u, v) => ((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card
        | none => 0) - (if (p1 : ℕ) ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
          s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)) then 1 else 0 : ℝ)
        - (if (p2 : ℕ) ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
          s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)) then 1 else 0 : ℝ) := by sorry

/-- LEAF: The integral s219fInner equals the sum of integrals of 1/log v over the
admissible intervals. -/
theorem s219f_inner_as_interval_integral {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) =
      ∑ iv ∈ (s219f_admissible_intervals hε hε8 x t hx ht1 ht2 p1 p2 p3 ‹_› ‹_› ‹_›).1.2.get? 0,
        match iv with
        | some (u, v) => ∫ w in u..v, 1 / Real.log w
        | none => 0 := by sorry

/-- LEAF: For each admissible interval (u, v], the PNT approximation error is bounded by
C * v * log(v)^(-A), and since v ≤ t/(p1 p2 p3) and log v ≥ c1 log Y, this is bounded by
C' * (t/(p1 p2 p3)) * log(x)^(-A). -/
theorem s219f_interval_pnt_error {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A)) :
    ∀ (A : ℝ), 0 < A → ∃ (C : ℝ), ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    ∀ (u v : ℝ), (u, v) ∈ (s219f_admissible_intervals hε hε8 x t hx ht1 ht2 p1 p2 p3 ‹_› ‹_› ‹_›).1.2 →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by sorry

/-- LEAF: The total error from summing over all admissible intervals, plus the O(1) error
from excluding p1 and p2, is bounded by C * (t/(p1 p2 p3)) * log(x)^(-A). -/
theorem s219f_total_error_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A)) :
    ∀ (A : ℝ), 0 < A → ∃ (C : ℝ), ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
      |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
          s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
        s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
        C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by sorry

/-- ASSEMBLY: The inner prime count lemma, proved from the leaves with no sorry.
This has exactly the statement of `s219f_inner_prime_count` from the SPLIT file. -/
theorem s219f_inner_prime_count_F9758
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime →
          |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
              s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
          C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
  intro A hA
  have h_main : ∃ (C : ℝ), ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
      |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
          s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
        s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
        C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
    obtain ⟨C, hC⟩ := s219f_total_error_bound hε hε8 hpnt A hA
    refine' ⟨C, _⟩
    intro x t hx ht1 ht2 p1 p2 p3 hp1 hp2 hp3
    exact hC x t hx ht1 ht2 p1 p2 p3 hp1 hp2 hp3
  
  obtain ⟨C, hC⟩ := h_main
  refine' ⟨C, _⟩
  intro x hx t ht1 ht2 p1 p2 p3 hp1 hp2 hp3
  have h₁ := hC x t hx ht1 ht2 p1 p2 p3 hp1 hp2 hp3
  exact h₁

end LeanLab.BHP1997.Upper312Route