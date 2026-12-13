import LeanLab.Halupczok2012.SPLIT_leaf_wu2004_thm5_sifted

/-!
Decomposition for the split step `split_bound_of_upper_half` in `SPLIT_leaf_wu2004_thm5_sifted`.
The target is: if the upper half of the interval has enough sifted primes, then the whole
interval has at least that many. This is purely a set inclusion fact: the upper-half primes
are a subset of all primes in the interval.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8679

open Finset
open scoped Classical

/-- LEAF: the set of primes in the upper half of the interval is a subset of the set of all
primes in the interval. The upper-half condition `x + x^0.971/2 < p` implies the basic
interval condition `x < p ≤ x + x^0.971`, so any element satisfying the former also satisfies
the latter. This is a purely set-theoretic fact with no arithmetic content. -/
theorem LEAF_upper_half_subset (δ x : ℝ) :
    ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) ⊆
    (kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
      ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) := by
  sorry

/-- LEAF: the cardinality of a subset is at most the cardinality of the whole set. This is the
standard `Finset.card_le_of_subset` specialized to our two filtered sets. -/
theorem LEAF_card_le_of_subset (δ x : ℝ) :
    ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card ≤
    ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
      ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  sorry

/-- LEAF: if a real number `a` is ≤ the cardinality of the upper-half set, and the upper-half
set's cardinality is ≤ the full set's cardinality, then `a` is ≤ the full set's cardinality.
This is just transitivity of `≤` on `ℝ`, with the cardinalities cast to reals. -/
theorem LEAF_trans_le_card (c x : ℝ) (h₁ : c ≤ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
    p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
      x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card) (h₂ : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
    p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
      x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card ≤ ((kRange x (x ^ (0.971 : ℝ))).filter
    (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧ ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card) :
    c ≤ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
      ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  sorry

/-- Assembly theorem: the exact statement of `split_bound_of_upper_half` from the three leaves
above. The proof is a short chain of `exact`, `rw`, `calc`, and `linarith` with no `sorry`. -/
theorem split_bound_of_upper_half_F8679 {δ x : ℝ} (c : ℝ) :
    c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  intro h
  have h_subset : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) ⊆
    (kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
      ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) := LEAF_upper_half_subset δ x
  have h_card : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card ≤
    ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
      ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := LEAF_card_le_of_subset δ x
  have h_main : (c * x ^ (0.971 : ℝ) / Real.log x ^ 2 : ℝ) ≤ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card := by exact_mod_cast h
  have h_final : (c * x ^ (0.971 : ℝ) / Real.log x ^ 2 : ℝ) ≤ ((kRange x (x ^ (0.971 : ℝ))).filter
    (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧ ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
    have h₁ : (c * x ^ (0.971 : ℝ) / Real.log x ^ 2 : ℝ) ≤ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card := h_main
    have h₂ : (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) ≤
      (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card : ℝ) := by
      exact_mod_cast h_card
    linarith
  exact_mod_cast h_final

end LeanLab.Halupczok2012.DecompF8679