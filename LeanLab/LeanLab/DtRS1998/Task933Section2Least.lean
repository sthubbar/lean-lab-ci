/-
AI wrote this Lean code for CODEX task933.
P0037 Section 2 pages 206 and 207, least summand of the first search.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task933Section2

namespace LeanLab.DtRS1998.Section2Coverage

/-- P0037 page 207. The first hit at an even entry at least six yields a
minimum prime summand if the search enumerates the odd primes in increasing
order and epsilon bounds the successful candidate. -/
theorem first_hit_minimal
    {a b ε e i : ℕ} (p : ℕ → ℕ) (Q : Set ℕ) (E : ℕ → Set ℕ)
    (hzero : E 0 = ∅)
    (hstep : ∀ j, E (j + 1) = E j ∪ (fun q => q + p j) '' Q)
    (hp : ∀ j, (p j).Prime) (hmono : StrictMono p)
    (henum : ∀ r, r.Prime → Odd r → ∃ j, p j = r)
    (hQ : Q = {q | q.Prime ∧ a - ε ≤ q ∧ q ≤ b})
    (ha : a ≤ e) (hb : e ≤ b) (hε : p i ≤ ε) (h6 : 6 ≤ e) (he : Even e)
    (hprev : e ∉ E i) (hhit : e ∈ E (i + 1)) :
    ∃ q, q.Prime ∧ (p i).Prime ∧ q + p i = e ∧
      ∀ r, r.Prime → (e - r).Prime → p i ≤ r := by
  obtain ⟨j, hj, q, hq, hsum⟩ := (mem_recurrence_iff p Q E hzero hstep (i + 1) e).mp hhit
  have hji : j = i := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact (hprev ((mem_recurrence_iff p Q E hzero hstep i e).mpr ⟨j, hlt, q, hq, hsum⟩)).elim
    · exact heq
  subst j
  have hqprime : q.Prime := by
    rw [hQ, Set.mem_ofPred_eq] at hq
    exact hq.1
  refine ⟨q, hqprime, hp i, hsum, ?_⟩
  intro r hr hdiff
  by_contra! hlt
  have hodd : Odd r := by
    rcases hr.eq_two_or_odd' with rfl | hodd
    · rcases hdiff.eq_two_or_odd' with heq | ⟨k, hk⟩
      · omega
      · obtain ⟨s, hs⟩ := he
        omega
    · exact hodd
  obtain ⟨j, hpr⟩ := henum r hr hodd
  have hltj : j < i := by
    by_contra! hle
    have hpi := hmono.monotone hle
    omega
  have hmem : e - r ∈ Q := by
    rw [hQ, Set.mem_ofPred_eq]
    exact ⟨hdiff, by omega, by omega⟩
  exact hprev ((mem_recurrence_iff p Q E hzero hstep i e).mpr
    ⟨j, hltj, e - r, hmem, by omega⟩)

#print axioms first_hit_minimal

end LeanLab.DtRS1998.Section2Coverage
