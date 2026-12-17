/-
SPLIT of route1207_np_prefix_kept from Route1207UpslackNonprincipalPrefix.lean, class CITED.
P0069 Baker Harman Pintz 1997, page 53 and page 3 display 1.8. The kept part of k_m is the sum
over three primes in the Lemma 33 region of psi(m / (p1 p2 p3), p3). This file splits the
non-principal prefix estimate into smaller leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.Rough514
import LeanLab.BHP1997.Task308

namespace LeanLab.BHP1997.DecompF10269
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF 1: The inner sum over n4 of χ(n4) ψ(n4, p3) is bounded by the rough character interval
bound. Since p3 ≥ Y^c1, we have ψ(n4, p3) ≤ ψ(n4, Y^c1), and the rough character interval bound
applies uniformly. -/
theorem leaf_inner_rough_sum_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (p3 : ℕ), p3.Prime → ∀ (Y : ℝ),
        (1 : ℝ) ≤ Y → Y ^ upperC1 ε ≤ (p3 : ℝ) →
        ∀ (T : ℝ), 0 ≤ T → T ≤ 2 * Y →
          ‖∑ n in Finset.Icc 1 ⌊T⌋₊,
            ((upperRough n (p3 : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
            C * T * Real.log x ^ (-A) := by
  sorry

/-- LEAF 2: The sum of reciprocals 1/(p1 p2 p3) over Y^c1 ≤ p3 < p2 < p1 < Y^c4 is bounded by
a constant independent of Y and ε. -/
theorem leaf_reciprocal_sum_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, ∀ (Y : ℝ), 1 ≤ Y →
      (∑ p1 in (Nat.primeFactors (1 : ℕ)).filter (fun p : ℕ => (Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)),
        ∑ p2 in (Nat.primeFactors (1 : ℕ)).filter (fun p : ℕ => (Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))),
          ∑ p3 in (Nat.primeFactors (1 : ℕ)).filter (fun p : ℕ => (Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ))),
            (1 : ℝ) / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) ≤ K := by
  sorry

/-- LEAF 3: The sum over primes p1, p2, p3 with the Lemma 33 condition of 1/(p1 p2 p3) is bounded
by a constant. (The actual sum is over primes in the range, not over primeFactors of 1.) -/
theorem leaf_reciprocal_sum_over_primes_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, ∀ (Y : ℝ), 1 ≤ Y →
      (∑ p1 in (Finset.filter (fun p : ℕ => (Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)) (Nat.primesUpTo (⌊Y ^ upperC4 ε⌋₊))),
        ∑ p2 in (Finset.filter (fun p : ℕ => (Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))) (Nat.primesUpTo (⌊p1⌋₊))),
          ∑ p3 in (Finset.filter (fun p : ℕ => (Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ))) (Nat.primesUpTo (⌊p2⌋₊))),
            (1 : ℝ) / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) ≤ K := by
  sorry

/-- LEAF 4: The twisted sum of upperKept can be rewritten as a sum over p1, p2, p3 of character
values times the inner sum over n4. -/
theorem leaf_kept_twisted_sum_rewrite
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {t : ℝ} (ht : t ≤ 2 * x ^ (11 / 20 + ε)) :
    (∑ m in (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q))
      = ∑ p1 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε) (Nat.primesUpTo (⌊(x ^ (11 / 20 + ε)) ^ upperC4 ε⌋₊))),
        ∑ p2 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) (Nat.primesUpTo (⌊p1⌋₊))),
          ∑ p3 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)) (Nat.primesUpTo (⌊p2⌋₊))),
            if upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε))) (Real.log p2 / Real.log (x ^ (11 / 20 + ε))) (Real.log p3 / Real.log (x ^ (11 / 20 + ε))) then
              (χ (p1 : ZMod q) * χ (p2 : ZMod q) * χ (p3 : ZMod q) : ℂ) *
                (∑ n4 in Finset.Icc 1 ⌊t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))⌋₊,
                  ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) * χ (n4 : ZMod q))
            else 0 := by
  sorry

/-- LEAF 5: The absolute value of the triple sum is bounded by the product of the reciprocal sum
bound and the inner rough sum bound. -/
theorem leaf_triple_sum_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ p1 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε) (Nat.primesUpTo (⌊(x ^ (11 / 20 + ε)) ^ upperC4 ε⌋₊))),
          ∑ p2 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) (Nat.primesUpTo (⌊p1⌋₊))),
            ∑ p3 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)) (Nat.primesUpTo (⌊p2⌋₊))),
              if upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε))) (Real.log p2 / Real.log (x ^ (11 / 20 + ε))) (Real.log p3 / Real.log (x ^ (11 / 20 + ε))) then
                (χ (p1 : ZMod q) * χ (p2 : ZMod q) * χ (p3 : ZMod q) : ℂ) *
                  (∑ n4 in Finset.Icc 1 ⌊t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))⌋₊,
                    ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) * χ (n4 : ZMod q))
              else 0‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem: the original route1207_np_prefix_kept statement, proved from the leaves
with NO sorry. -/
theorem route1207_np_prefix_kept_F10269
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, hC⟩ := leaf_triple_sum_bound hε hε8 hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have h₁ : (∑ m in (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q))
    = (∑ p1 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε) (Nat.primesUpTo (⌊(x ^ (11 / 20 + ε)) ^ upperC4 ε⌋₊))),
      ∑ p2 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) (Nat.primesUpTo (⌊p1⌋₊))),
        ∑ p3 in (Finset.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)) (Nat.primesUpTo (⌊p2⌋₊))),
          if upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε))) (Real.log p2 / Real.log (x ^ (11 / 20 + ε))) (Real.log p3 / Real.log (x ^ (11 / 20 + ε))) then
            (χ (p1 : ZMod q) * χ (p2 : ZMod q) * χ (p3 : ZMod q) : ℂ) *
              (∑ n4 in Finset.Icc 1 ⌊t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))⌋₊,
                ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) * χ (n4 : ZMod q))
          else 0) := by
    apply leaf_kept_twisted_sum_rewrite hε hε8 hx hq χ hχ ht
  rw [h₁]
  have h₂ := hC x hx q hq hqx χ hχ t ht
  exact h₂

end LeanLab.BHP1997.DecompF10269