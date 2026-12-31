/-
Split of the modified pair statement in Statements.lean: the range from 1457284
through 10 ^ 8 is cut in half at 5 * 10 ^ 7 for both the decomposition step and the
square-root comparison. Each half is strictly weaker than the whole, and the assembly
is a case split on the half holding N. The least pair member is built here from the
existence leaf; the square-root comparison is the remaining arithmetic content.
-/
import LeanLab.SteinStein1965.Statements

namespace LeanLab.SteinStein1965

/-- LEAF. Decomposition step, lower half: every N with N % 4 = 2 and 1457284 ≤ N ≤ 5 * 10 ^ 7
admits at least one q with q ≤ N, q in IsP1 and N - q in IsP1. Drops the leastness clause and
the square-root comparison of the full statement. -/
theorem leaf_noteP1_decomp_low (N : ℕ) (hN : N % 4 = 2) (hlo : 1457284 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) := by
  sorry

/-- LEAF. Decomposition step, upper half: every N with N % 4 = 2 and 5 * 10 ^ 7 ≤ N < 10 ^ 8
admits at least one q with q ≤ N, q in IsP1 and N - q in IsP1. Drops the leastness clause and
the square-root comparison of the full statement. -/
theorem leaf_noteP1_decomp_high (N : ℕ) (hN : N % 4 = 2) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N < 10 ^ 8) : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) := by
  sorry

/-- LEAF. Square-root comparison, lower half: for every N with N % 4 = 2 and
1457284 ≤ N ≤ 5 * 10 ^ 7 and every least pair member q for N, the inequality q * q < N holds.
Assumes the least pair instead of constructing it and drops the existence content. -/
theorem leaf_noteP1_sqrt_bound_low (N : ℕ) (hN : N % 4 = 2) (hlo : 1457284 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) (q : ℕ) (hq : IsLeastP1Pair N q) : q * q < N := by
  sorry

/-- LEAF. Square-root comparison, upper half: for every N with N % 4 = 2 and
5 * 10 ^ 7 ≤ N < 10 ^ 8 and every least pair member q for N, the inequality q * q < N holds.
Assumes the least pair instead of constructing it and drops the existence content. -/
theorem leaf_noteP1_sqrt_bound_high (N : ℕ) (hN : N % 4 = 2) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N < 10 ^ 8) (q : ℕ) (hq : IsLeastP1Pair N q) : q * q < N := by
  sorry

/-- From any IsP1 decomposition of N, the least member of the decomposition exists and
satisfies the leastness clause; the square-root comparison is then supplied separately. -/
private lemma exists_least_p1_pair (N : ℕ)
    (hex : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q)) : ∃ q, IsLeastP1Pair N q := by
  classical
  refine ⟨Nat.find hex, ?_, ?_, ?_, ?_⟩
  · exact (Nat.find_spec hex).1
  · exact (Nat.find_spec hex).2.1
  · exact (Nat.find_spec hex).2.2
  · intro r hr hP1r hP1Nr
    have hle : r ≤ N := by
      have hs := (Nat.find_spec hex).1
      omega
    have hrP : r ≤ N ∧ IsP1 r ∧ IsP1 (N - r) := ⟨hle, hP1r, hP1Nr⟩
    have hmin := Nat.find_min' hex hrP
    omega

/-- The split statement, assembled from the four half-range leaves. The decomposition step
is case split on the half holding N; the least pair member is built from the decomposition;
the square-root comparison is case split the same way. -/
theorem noteP1_cited_split : NoteClaimP1 := by
  intro N hN hlo hhi
  have hex : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) := by
    by_cases hle : N ≤ 5 * 10 ^ 7
    · exact leaf_noteP1_decomp_low N hN hlo hle
    · exact leaf_noteP1_decomp_high N hN (by omega) hhi
  obtain ⟨q, hleast⟩ := exists_least_p1_pair N hex
  refine ⟨q, hleast, ?_⟩
  by_cases hle : N ≤ 5 * 10 ^ 7
  · exact leaf_noteP1_sqrt_bound_low N hN hlo hle q hleast
  · exact leaf_noteP1_sqrt_bound_high N hN (by omega) hhi q hleast

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.noteP1_cited_split
