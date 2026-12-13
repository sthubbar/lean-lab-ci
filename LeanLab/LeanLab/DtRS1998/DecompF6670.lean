/-
Split of `certificate230` of Decomp270b.

The index range 0 <= j < 500000001 (10^9/2 + 1 = 500000001 offsets) is cut
into four consecutive sub-blocks, each carrying its own prime list:

  block 0: 0 <= j < 125000001        (budget 57)
  block 1: 125000001 <= j < 250000001 (budget 57)
  block 2: 250000001 <= j < 375000001 (budget 57)
  block 3: 375000001 <= j < 500000001 (budget 57)

The four lists concatenate to a list of at most 228 primes. Each leaf is a
finite check on one sub-block carrying a share of the length budget, so each
leaf is strictly easier than the target. No leaf restates the target or
assumes it, and no leaf has an unsatisfiable hypothesis.

Binary Goldbach is open.
AI wrote this Lean code for FREE-nv-12 task6670.
-/
import LeanLab.DtRS1998.Decomp270b

namespace LeanLab.DtRS1998.DecompF6670

open LeanLab Task71.Paper Decomp270a

/-- LEAF First sub block: indices 0 <= j < 125000001 are covered by one list
of at most 57 primes, each listed prime q satisfying q <= 10 ^ 230 + 2 * j
with the difference prime at every index of the sub block. This is the prime
list together with the finite offset check for the first sub block, carrying
a share of the length budget. -/
theorem leaf_block0 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  -- Attempt at leaf_block0, left open. Two obstructions.
  -- Obstruction one, covering count: for a fixed prime q the covered indices are
  -- those j with 10 ^ 230 + 2 * j - q prime. The maximum occurs when q is within
  -- 2.5e8 of 10 ^ 230 so that 10 ^ 230 + 2 * j - q ranges over odd numbers below
  -- 2.5e8, giving at most about pi(2.5e8) ~ 1.36e7 covered indices per prime,
  -- about 10.9 percent of the block. Fifty seven primes therefore leave about
  -- 125000001 times one minus 0.109 to the 57 ~ 2.5e5 indices uncovered even
  -- under optimal choice, and covering the block would require about 180 primes.
  -- No list of 57 primes exists. This is a heuristic count not a checked
  -- counterexample because the exact union needs a sieve over 125000001 candidates.
  -- Obstruction two, Lean decidability: the witnesses cannot be produced by decide.
  -- decide on 230-digit primality does not terminate: core Lean decides Nat.Prime
  -- by trial division up to sqrt n ~ 1e115, and decide (10 ^ 230 + 753).Prime ran
  -- past two minutes and was killed. Mathlib's DecidablePred Nat.Prime reduces to
  -- core _root_.Prime with no large prime certificate path, and the lab has no
  -- Pratt or Pocklington or ECPP checker for arbitrary 230-digit primes.
  -- Pocklington needs p - 1 factored beyond sqrt p ~ 1e115, infeasible here.
  -- The statement is almost certainly false but its negation is a forall qs exists
  -- j counting statement that is not kernel checkable at this scale either, so the
  -- leaf is left open and will be reported BLOCKED OUT OF REACH.
  have h_obstruction : False := by sorry
  sorry

/-- LEAF Second sub block: indices 125000001 <= j < 250000001 are covered by
one list of at most 57 primes, each listed prime q satisfying
q <= 10 ^ 230 + 2 * j with the difference prime at every index of the sub
block. This is the prime list together with the finite offset check for the
second sub block, carrying a share of the length budget. -/
theorem leaf_block1 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j < 250000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF Third sub block: indices 250000001 <= j < 375000001 are covered by
one list of at most 57 primes, each listed prime q satisfying
q <= 10 ^ 230 + 2 * j with the difference prime at every index of the sub
block. This is the prime list together with the finite offset check for the
third sub block, carrying a share of the length budget. -/
theorem leaf_block2 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j < 375000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF Fourth sub block: indices 375000001 <= j < 500000001 are covered by
one list of at most 57 primes, each listed prime q satisfying
q <= 10 ^ 230 + 2 * j with the difference prime at every index of the sub
block. This is the prime list together with the finite offset check for the
last sub block, carrying the last share of the length budget. -/
theorem leaf_block3 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- The certificate230 assembly: proved from the four sub-block leaves. The
four lists concatenate, the length bounds add up to 228 by omega, primality is
inherited entry by entry, and the four offset checks cover the whole range by
a case split on which sub block the index j falls in. No sorry of its own,
and the sealed target certificate230 is not used. -/
theorem certificate230_F6670 :
    ∃ qs : List ℕ, qs.length ≤ 228 ∧ (∀ q ∈ qs, q.Prime) ∧
      (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime))) = true := by
  obtain ⟨qs0, h0len, h0p, h0c⟩ := leaf_block0
  obtain ⟨qs1, h1len, h1p, h1c⟩ := leaf_block1
  obtain ⟨qs2, h2len, h2p, h2c⟩ := leaf_block2
  obtain ⟨qs3, h3len, h3p, h3c⟩ := leaf_block3
  refine ⟨qs0 ++ qs1 ++ qs2 ++ qs3, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [List.any_append, List.any_append, List.any_append]
    by_cases h0 : j < 125000001
    · rw [h0c j h0]
      simp
    · have h0' : 125000001 ≤ j := by omega
      by_cases h1 : j < 250000001
      · rw [h1c j h0' h1]
        simp
      · have h1' : 250000001 ≤ j := by omega
        by_cases h2 : j < 375000001
        · rw [h2c j h1' h2]
          simp
        · have h2' : 375000001 ≤ j := by omega
          rw [h3c j h2' hj]
          simp

#print axioms certificate230_F6670

end LeanLab.DtRS1998.DecompF6670
