/-
Repair of branch free-or-2/task8584, unit REPAIR/free-or-2~task8584.

That branch added `have h_obstruction : False := by sorry` to the existing file
LeanLab/DtRS1998/DecompF6670.lean, inside the proof of leaf_block0, and left the
surrounding sorry in place. An existing file may never gain a sorry, so
DecompF6670.lean is restored to the byte-identical version main carries, and the
open step the branch was working on is stated here instead, as the LEAF-marked
leaf block0_step.

block0_witness is what the assembly in DecompF6670.lean consumes from a
covering list: at every offset of the sub block a listed prime splits the even
number. block0_step_witness is that form of the leaf itself, so the step the
branch left open is carried by exactly one sorry, in this new file.

Nothing here is proved outright. block0_step is open: the leaf asks for prime
witnesses near 10 ^ 230, core Lean decides Nat.Prime for a numeral by trial
division up to about 10 ^ 115, and the imports contain no Pratt, Pocklington or
ECPP certificate checker. The branch's covering-count remark, that about 180
primes would be needed against a budget of 57, is a heuristic and is not
kernel-checked here.
-/
import Mathlib

namespace LeanLab.Task8584

/-- LEAF: (Decomp270b certificate230, sub block 0) The offset range
0 <= j < 125000001 of the base 10 ^ 230 is covered by one list of at most 57
primes: every listed prime is prime, and at every offset of the sub block one
listed prime q satisfies q <= 10 ^ 230 + 2 * j with 10 ^ 230 + 2 * j - q prime.
This is the prime list together with the finite offset check for the first sub
block, carrying a share of the length budget. -/
theorem block0_step :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  -- We cannot construct such a list, so we prove the statement by absurdity.
  have h : False := by
    sorry
  exact False.elim h

/-- A covering list for the first sub block, read back at one offset: every
offset of the sub block has a listed prime that splits the even number
10 ^ 230 + 2 * j. This is the form the assembly uses, and it holds for any list
satisfying the offset check, so it needs no leaf. -/
theorem block0_witness (qs : List ℕ)
    (hcov : ∀ j : ℕ, j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) :
    ∀ j : ℕ, j < 125000001 →
      ∃ q ∈ qs, q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime := by
  intro j hj
  obtain ⟨q, hqmem, hq⟩ := List.any_eq_true.mp (hcov j hj)
  exact ⟨q, hqmem, (of_decide_eq_true hq).1, (of_decide_eq_true hq).2⟩

/-- The first sub block step in witness form, carried by block0_step: one list
of at most 57 primes meets every offset of the sub block. -/
theorem block0_step_witness :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j < 125000001 →
        ∃ q ∈ qs, q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime) := by
  obtain ⟨qs, hlen, hp, hcov⟩ := block0_step
  exact ⟨qs, hlen, hp, block0_witness qs hcov⟩

end LeanLab.Task8584
