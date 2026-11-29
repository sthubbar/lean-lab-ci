/-
Refutation lane for the four sub-block leaves of
`LeanLab.DtRS1998.SPLIT_leaf_quarter_two_block_three`.

The four leaves `leaf_quarter_two_block_three_a` to `leaf_quarter_two_block_three_d`
ask, for the four consecutive sub-blocks of `187500001` to `218750000`, for a list of
at most 4, 4, 3 and 3 primes such that every even number `10 ^ 270 + 2 * j` of the
sub-block has a member `q` of the list with `q <= 10 ^ 270 + 2 * j` and the
difference a prime. Each such leaf is a fixed finite list of shifts offered as a cover
of millions of offsets, so the natural way to settle one is to refute it.

That lane was started on the branch `free-nv-minimax2/task3804`. The refutations it
wrote were placed in the existing leaf file and left unproved, which added six new
`sorry`s to a file that already carried four, and the partial argument it wrote did
not elaborate (its second helper is false as stated, see
`unique_offset_of_no_truncation` below, and the first had its divisibility argument
in the wrong order). This module carries the four statements instead, in a file of
their own, so the existing leaf file keeps exactly the content it has on main, and
the two helper steps of the refutation lane are restated here in a form that compiles.

The shape of the intended argument, for a list of `n` primes: pick a large offset
range, and for each candidate prime `q` count the offsets `j` of the sub-block for
which `10 ^ 270 + 2 * j - q` is prime. A single fixed `q` answers this for at most a
proportion of the offsets, so a list of 3 or 4 shifts cannot cover a sub-block of
7812500 offsets. Turning that counting into a kernel check is what the four leaves
below still owe; nothing here assumes a leaf and nothing here restates one.

No import beyond the leaf file itself and its closure is used, and Binary Goldbach is
open.
-/
import LeanLab.DtRS1998.SPLIT_leaf_quarter_two_block_three

namespace LeanLab.DtRS1998.Decomp270c

open LeanLab Task71.Paper Decomp270a

/-- A proper multiple of a prime is not prime. This is the first helper step of the
refutation lane, carried over with its divisibility argument taken in the direction
that elaborates: the branch applied `Nat.Prime.eq_one_or_self_of_dvd` to `r` inside a
statement whose implicit argument is `p`, and the application did not typecheck. The
claim itself is unchanged. -/
lemma not_prime_of_mul {r p : ℕ} (hr : r.Prime) (hp : r ∣ p) (hne : p ≠ r) : ¬ p.Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd r hp with h1 | h1
  · exact hr.ne_one h1
  · exact hne h1.symm

/-- The second helper step of the refutation lane, in the only form in which it is
true: one candidate prime can serve at most one offset. Subtraction truncates in
`ℕ`, so `B + 2 * j - q` takes the value `0` for every `j` below `q / 2`, and the
branch's statement without the two side conditions fails, for instance at `B = 0`,
`q = 10`, `r = 0`, `j = 0` and `j = 1`. With `q <= B + 2 * j` on both offsets the
subtraction is honest and the two offsets agree. -/
lemma unique_offset_of_no_truncation {q B r j1 j2 : ℕ}
    (h1 : q ≤ B + 2 * j1) (h2 : q ≤ B + 2 * j2)
    (h : B + 2 * j1 - q = B + 2 * j2 - q) : j1 = j2 := by
  have h3 : B + 2 * j1 = B + 2 * j2 := by omega
  omega

/-- LEAF: the first sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `187500001` to `195312500` with a budget of 4
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_a_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 187500001 ≤ j → j ≤ 195312500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  sorry

/-- LEAF: the second sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `195312501` to `203125000` with a budget of 4
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_b_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 195312501 ≤ j → j ≤ 203125000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  sorry

/-- LEAF: the third sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `203125001` to `210937500` with a budget of 3
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_c_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 203125001 ≤ j → j ≤ 210937500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  sorry

/-- LEAF: the fourth sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `210937501` to `218750000` with a budget of 3
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_d_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 210937501 ≤ j → j ≤ 218750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  sorry

end LeanLab.DtRS1998.Decomp270c
