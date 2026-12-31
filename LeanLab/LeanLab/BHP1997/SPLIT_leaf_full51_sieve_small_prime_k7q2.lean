/-
Split of the small-prime remainder `leaf_full51_sieve_small_prime_k7q2` at the
intermediate logarithmic cutoff `t = exp((log x)^(19/20))`.

For large x the lower sieve cutoff `exp((log x)^(9/10))` is below `t`, and `t` is
below `Y^ε = (x^(11/20+ε))^ε`, so the split separates the small-prime remainder
into two nonempty ranges of new primes.

* Leaf 1 is the low range `p < t`.
* Leaf 2 is the high range `t ≤ p`.

The assembly adds the two Full51 bounds with `full51_add` and changes the
coefficient family with `full51_congr` along the proved filter partition.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_sieve

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- Finite partition of the small-prime remainder sum at the intermediate cutoff. -/
private theorem sieve_small_prime_split_terms_k7q2 {ε x t : ℝ} (m : ℕ) :
    (∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
        ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε) ∧ (p : ℝ) < t),
      upperRough (m / p) (p : ℝ)) +
    (∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
        ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε) ∧ t ≤ (p : ℝ)),
      upperRough (m / p) (p : ℝ)) =
    ∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
        (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
      upperRough (m / p) (p : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := m.primeFactors.filter (fun p : ℕ =>
      (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
        (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
      (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε))
    (p := fun p : ℕ => (p : ℝ) < t)
    (f := fun p : ℕ => upperRough (m / p) (p : ℝ))
  simpa only [Finset.filter_filter, and_assoc, not_lt] using hsplit

/-- LEAF: 1 of 2, the small-prime remainder restricted to a new prime below the
intermediate cutoff `exp((log x)^(19/20))`. -/
theorem leaf_full51_sieve_small_prime_low_k7q2 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
        ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε) ∧
        (p : ℝ) < Real.exp (Real.log x ^ (19 / 20 : ℝ))),
      upperRough (m / p) (p : ℝ)) := by
  sorry

/-- LEAF: 2 of 2, the small-prime remainder restricted to a new prime at least the
intermediate cutoff `exp((log x)^(19/20))`. -/
theorem leaf_full51_sieve_small_prime_high_k7q2 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
        ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε) ∧
        Real.exp (Real.log x ^ (19 / 20 : ℝ)) ≤ (p : ℝ)),
      upperRough (m / p) (p : ℝ)) := by
  sorry

/-- The two small-prime remainder pieces assemble along the proved finite filter
partition. -/
theorem leaf_full51_sieve_small_prime_k7q2_split (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p ∈ m.primeFactors.filter (fun p : ℕ =>
        (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
      upperRough (m / p) (p : ℝ)) := by
  have hlow := leaf_full51_sieve_small_prime_low_k7q2 h4 h9 hε hε8
  have hhigh := leaf_full51_sieve_small_prime_high_k7q2 h4 h9 hε hε8
  have hsum := full51_add hlow hhigh
  refine full51_congr hsum ⟨0, fun x hx m _ => ?_⟩
  exact sieve_small_prime_split_terms_k7q2 (ε := ε) (x := x) (m := m)
    (t := Real.exp (Real.log x ^ (19 / 20 : ℝ)))

end LeanLab.BHP1997.Fable1129EM0Families
