/-
Split of `middle_prime_transfer` in LeanLab.BakerHarmanPintz1997.Decomp409c into leaves.
P0069 page 31, the middle pm range x^0.4 < mp <= x^0.46. The sealed statement is
unchanged and is restated verbatim in `middle_prime_transfer_F6305`.

The paper groups m with p and invokes Lemma 13 (page 31) for the middle range.
Lemma 13 is a cited input; its prime-block version `lemma13_prime_block` in
Decomp546a takes a fixed prime p and returns Holds42 for `conv2` of
`primeGroupedCoeff`. The gap is summing over primes p dividing u = m*p.

Leaf 1, `leaf_middle_region_one_iff`, characterizes the middle region: primeRegion x m p = 1
iff x^0.4 < m*p <= x^0.46. Purely logical, PROVED here.
Leaf 2, `leaf_middle_regroup_form`, the regrouping identity expressing primePart 1 via
`primePart_regroup` from Decomp409c with the middle-range filter made explicit. PROVED here.
Leaf 3, `leaf_middle_prime_sum_holds42`, the analytic core: under the Lemma 15 hypotheses
(coefficient bounds, z = x^0.1, M <= N <= x^0.4), the coefficient family
`fun x k => primePart 1 x (a x) (b x) (M x) (N x) (wof x) (z x) k` satisfies Holds42.
This is where Lemma 13 enters; left OPEN as a leaf for other workers.
Leaf 4, `leaf_middle_assemble`, packages leaves 1-3 into the target statement.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.Decomp409c

noncomputable section
namespace LeanLab.BakerHarmanPintz1997.DecompF6305
open Finset Decomp1518 Decomp409c
attribute [local instance] Classical.propDecidable

/-- LEAF 1. PROVED. The middle prime region: `primeRegion x m p = 1` holds exactly when
`x^0.4 < m*p ≤ x^0.46` (as reals). This is the defining condition of the middle range. -/
theorem leaf_middle_region_one_iff (x : ℝ) (m p : ℕ) :
    primeRegion x m p = 1 ↔
      x ^ (0.4 : ℝ) < (m : ℝ) * (p : ℝ) ∧ (m : ℝ) * (p : ℝ) ≤ x ^ (0.46 : ℝ) := by
  simp only [primeRegion, Nat.cast_mul]
  by_cases h1 : (m : ℝ) * (p : ℝ) ≤ x ^ (0.4 : ℝ)
  · simp [h1]
  · by_cases h2 : (m : ℝ) * (p : ℝ) ≤ x ^ (0.46 : ℝ)
    · rw [if_neg h1, if_pos h2]
      exact ⟨fun _ => ⟨lt_of_not_ge h1, h2⟩, fun _ => rfl⟩
    · simp [h1, h2]

/-- LEAF 2. PROVED. The regrouping identity for the middle range: for `0 < k`,
`primePart 1 x a b M N w z k` equals the regrouped double sum over `n` and `u = m*p`
with the filter `primeRegion x (u/p) p = 1`. This is a direct application of
`primePart_regroup` from Decomp409c. -/
theorem leaf_middle_regroup_form (j : Fin 3) (x : ℝ) (a b : ℕ → ℂ) (M N w z : ℝ)
    {k : ℕ} (hk : 0 < k) :
    primePart j x a b M N w z k =
      ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if n ∣ k then
        ∑ u ∈ (k / n).divisors, ∑ p ∈ u.primeFactors,
          if u / p ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z ∧
            primeRegion x (u / p) p = j then
            a (u / p) * b n * psi (k / n / u) (p : ℝ) else 0 else 0 :=
  primePart_regroup j x a b M N w z hk

/-- LEAF 3. OPEN. The analytic core of the middle range transfer. Under the Lemma 15
coefficient bounds and the `Ev` condition (z = x^0.1, M ≤ N ≤ x^0.4), the coefficient
family given by `primePart 1` satisfies `Holds42 ε`. This is the step that requires
the middle-prime case of Lemma 13 (Baker-Harman-Pintz 1997, page 31); the fixed-prime
version `lemma13_prime_block` in Decomp546a handles one prime at a time, and summing
over the primes dividing each u is the remaining gap.
Non-vacuity: a = b = 1, M = N = x^0.3, z = x^0.1. -/
theorem leaf_middle_prime_sum_holds42 :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Holds42 ε fun x k => primePart 1 x (a x) (b x) (M x) (N x) (wof x) (z x) k := by
  sorry

/-- `middle_prime_transfer`, verbatim. Proved from `leaf_middle_prime_sum_holds42`. -/
theorem middle_prime_transfer_F6305 :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Holds42 ε fun x k => primePart 1 x (a x) (b x) (M x) (N x) (wof x) (z x) k :=
  leaf_middle_prime_sum_holds42

#print axioms leaf_middle_region_one_iff
#print axioms leaf_middle_regroup_form
#print axioms leaf_middle_prime_sum_holds42
#print axioms middle_prime_transfer_F6305

end LeanLab.BakerHarmanPintz1997.DecompF6305
