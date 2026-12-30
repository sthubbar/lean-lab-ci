/-
Split the large-prime remainder into the part below three and the part at least three.
The assembly uses the two new estimates and a finite filter partition.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_D_three_sieve

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- Finite partition of the triple large-prime remainder by whether the new prime is below three. -/
private theorem D_three_large_prime_split_terms {ε x : ℝ} (m : ℕ) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) +
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) =
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
      (pairBase ε (expo ε x p1) (expo ε x p2) ∧
        regionD ε (expo ε x p1) (expo ε x p2) ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
        expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
          1/2+(2*(1/16-1/10^5))/4-2*ε)
  · simp only [if_pos hc]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
        (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)))
      (p := fun p : ℕ => (3 : ℝ) ≤ (p : ℝ))
      (f := fun p : ℕ => upperRough (m / (p1 * p2 * p3) / p) (p : ℝ))
    rw [add_comm]
    simpa only [Finset.filter_filter, and_assoc, not_le] using hsplit
  · simp only [if_neg hc, zero_add, add_zero]

/-- LEAF: the first estimate restricts the new prime to values below three.
This is the lower piece of the finite partition used by the assembly. -/
theorem leaf_full51_D_three_sieve_large_prime_below_three
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  sorry

/-- LEAF: the second estimate restricts the new prime to values at least three.
This is the upper piece of the finite partition used by the assembly. -/
theorem leaf_full51_D_three_sieve_large_prime_above_three
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  sorry

/-- The two estimates assemble along the proved finite filter partition. -/
theorem leaf_full51_D_three_sieve_large_prime_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors, if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧ (pairBase ε (expo ε x p1) (expo ε x p2) ∧ regionD ε (expo ε x p1) (expo ε x p2) ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧ expo ε x p1 + expo ε x p2 + expo ε x p3 ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ => (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)), upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  have hbelow := leaf_full51_D_three_sieve_large_prime_below_three h4 h9 hε hε8
  have habove := leaf_full51_D_three_sieve_large_prime_above_three h4 h9 hε hε8
  have hsum := full51_add hbelow habove
  refine full51_congr hsum ⟨0, fun x hx m _ => ?_⟩
  have hid := D_three_large_prime_split_terms (ε := ε) (x := x) m
  exact hid

end LeanLab.BHP1997.Fable1129EM0Families

