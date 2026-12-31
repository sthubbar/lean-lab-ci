/-
Split of the least-prime square claim in Statements.lean.
The range from 63276 through 10 ^ 8 is cut in half at 5 * 10 ^ 7 for both the
decomposition step and the square-root comparison. Each half is strictly weaker
than the whole claim, and the assembly is a case split on the half holding N.
The least prime member is built here from the existence leaf; the square-root
comparison is the remaining arithmetic content.
-/
import LeanLab.SteinStein1965.Statements

namespace LeanLab.SteinStein1965

/-- LEAF. Decomposition step, lower half: every even N with 63276 ≤ N ≤ 5 * 10 ^ 7
admits at least one q with 3 ≤ q, q prime and N - q prime. Drops the leastness
clause and the square-root comparison of the full statement. -/
theorem leaf_noteP_decomp_low (N : ℕ) (hN : N % 2 = 0) (hlo : 63276 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime := by
  sorry

/-- LEAF. Decomposition step, upper half: every even N with 5 * 10 ^ 7 ≤ N ≤ 10 ^ 8
admits at least one q with 3 ≤ q, q prime and N - q prime. Drops the leastness
clause and the square-root comparison of the full statement. -/
theorem leaf_noteP_decomp_high (N : ℕ) (hN : N % 2 = 0) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N ≤ 10 ^ 8) : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime := by
  sorry

/-- LEAF. Square-root comparison, lower half: for every even N with
63276 ≤ N ≤ 5 * 10 ^ 7 and every least prime member q for N, the inequality
q * q < N holds. Assumes the least prime member instead of constructing it and
drops the existence content. -/
theorem leaf_noteP_sqrt_bound_low (N : ℕ) (hN : N % 2 = 0) (hlo : 63276 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) (q : ℕ) (hq : IsLeastGoldbachPrime N q) : q * q < N := by
  sorry

/-- LEAF. Square-root comparison, upper half: for every even N with
5 * 10 ^ 7 ≤ N ≤ 10 ^ 8 and every least prime member q for N, the inequality
q * q < N holds. Assumes the least prime member instead of constructing it and
drops the existence content. -/
theorem leaf_noteP_sqrt_bound_high (N : ℕ) (hN : N % 2 = 0) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N ≤ 10 ^ 8) (q : ℕ) (hq : IsLeastGoldbachPrime N q) : q * q < N := by
  sorry

/-- From any Goldbach prime decomposition of N, the least member of the
decomposition exists and satisfies the leastness clause; the square-root
comparison is then supplied separately. -/
private lemma exists_least_goldbach_prime (N : ℕ)
    (hex : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime) : ∃ q, IsLeastGoldbachPrime N q := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2, ?_⟩
  intro r h3 hrq hp hNr
  have hmin := Nat.find_min' hex ⟨h3, hp, hNr⟩
  omega

/-- The split statement, assembled from the four half-range leaves. The
decomposition step is case split on the half holding N; the least prime member is
built from the decomposition; the square-root comparison is case split the same
way. -/
theorem noteP_cited_split : NoteClaimP := by
  intro N hN hlo hhi
  have hex : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime := by
    by_cases hle : N ≤ 5 * 10 ^ 7
    · exact leaf_noteP_decomp_low N hN hlo hle
    · exact leaf_noteP_decomp_high N hN (by omega) hhi
  obtain ⟨q, hleast⟩ := exists_least_goldbach_prime N hex
  refine ⟨q, hleast, ?_⟩
  by_cases hle : N ≤ 5 * 10 ^ 7
  · exact leaf_noteP_sqrt_bound_low N hN hlo hle q hleast
  · exact leaf_noteP_sqrt_bound_high N hN (by omega) hhi q hleast

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.noteP_cited_split
