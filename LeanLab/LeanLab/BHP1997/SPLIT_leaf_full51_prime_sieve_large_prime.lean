/-
Split of the large-prime remainder `leaf_full51_prime_sieve_large_prime` into the part
with the new prime below three and the part with the new prime at least three. The
sealed statement stays unchanged in the parent file; the assembly below uses only the
two new estimates and a finite filter partition.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_prime_sieve

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- Finite partition of the large-prime remainder sum by whether the new prime is below three. -/
private theorem prime_sieve_large_prime_split_terms {ε x : ℝ} (m : ℕ) :
    (∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) +
    (∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) =
    (∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  by_cases hc : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
  · simp only [if_pos hc]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (m / p1).primeFactors.filter (fun p : ℕ =>
        (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)))
      (p := fun p : ℕ => (3 : ℝ) ≤ (p : ℝ))
      (f := fun p : ℕ => upperRough (m / p1 / p) (p : ℝ))
    rw [add_comm]
    simpa only [Finset.filter_filter, and_assoc, not_le] using hsplit
  · simp only [if_neg hc, add_zero]

/-- LEAF: 1 of 2, the large-prime remainder restricted to a new prime below three. -/
theorem leaf_full51_prime_sieve_large_prime_below_three (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  sorry

/-- LEAF: 2 of 2, the large-prime remainder restricted to a new prime at least three. -/
theorem leaf_full51_prime_sieve_large_prime_above_three (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  sorry

/-- The two remainder pieces assemble along the proved finite filter partition. -/
theorem leaf_full51_prime_sieve_large_prime_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (fun x m => ∑ p1 ∈ m.divisors, if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2 then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ => (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)), upperRough (m / p1 / p) (p : ℝ) else 0) := by
  have hbelow := leaf_full51_prime_sieve_large_prime_below_three h4 h9 hε hε8
  have habove := leaf_full51_prime_sieve_large_prime_above_three h4 h9 hε hε8
  have hsum := full51_add hbelow habove
  refine full51_congr hsum ⟨0, fun x hx m _ => ?_⟩
  exact prime_sieve_large_prime_split_terms (ε := ε) (x := x) m

end LeanLab.BHP1997.Fable1129EM0Families
