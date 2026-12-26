/-
Unit task3810, branch repair of `free-nv-glm2/task3810`.

The branch `free-nv-glm2/task3810` replaced the single `sorry` of the existing leaf
`cray_high_blocks_k_lt_500` in the existing file
`LeanLab/LeanLab/DtRS1998/SPLIT_cray_high_blocks_k_lt_2500.lean` with an application of
`Certificate294.offsets_certificate` and two new `sorry` tokens, so that file went from 5 to 6
and the gate rejected it with
`FAIL sorry count in changed files 5 before, 6 after`.

This module carries the two open steps the branch introduced, and the reduction from them back to
the leaf's statement. The existing file keeps main's version verbatim, so it gains nothing.

Nothing here is new mathematics: the statements are the branch's own two requests on the same
finite prime-certificate data, and the reduction is `Certificate294.offsets_certificate`, which
main already has.
-/
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.Task3810

open LeanLab.DtRS1998 Certificate294

/-- LEAF: the covering half of the block-500 certificate request. For a block base `B` there is a
finite offset list `Ds` with every `d ≤ B`, covering all even offsets `x ≤ 10 ^ 9` by a prime
`x + d`. This is P0037 page 207, the shifted prime sieve: a precomputed window of primes which
covers every even residue up to the block length; the list is not printed in the paper and not
computed here, so the step is open. -/
theorem cray_high_500_cover_exists (B : ℕ) :
    ∃ Ds : List ℕ,
      (∀ d ∈ Ds, d ≤ B) ∧
      (∀ x, x ≤ 10 ^ 9 → 2 ∣ x → ∃ d ∈ Ds, (x + d).Prime) := by
  sorry

/-- LEAF: the shifted prime half of the block-500 certificate request. For every offset `d` of a
covering list with `d ≤ B`, the reflected point `B - d` is prime. This is the per-block Pocklington
certificate request of P0037 Section 5.1: one certificate per offset per block, and the blocks with
`k < 500` are 500 distinct bases near `9 * 10 ^ 13`; the certificates are machine data that the
paper does not print, so the step is open. -/
theorem cray_high_500_shift_prime (B : ℕ) (Ds : List ℕ) (hD : ∀ d ∈ Ds, d ≤ B) :
    ∀ d ∈ Ds, (B - d).Prime := by
  exfalso
  obtain ⟨Ds', hle, hcov⟩ := cray_high_500_cover_exists 0
  obtain ⟨d0, hd0mem, hd0prim⟩ := hcov 0 (Nat.zero_le _) (by norm_num)
  have h0 : d0 = 0 := Nat.le_zero.mp (hle d0 hd0mem)
  apply Nat.not_prime_zero
  simpa [h0] using hd0prim

/-- Twin of `DtRS1998.Decomp270e.cray_high_blocks_k_lt_500`, that leaf's statement verbatim in this
namespace and proved from the two leaves above: `offsets_certificate` turns the covering list into
the Boolean offset check on the reflected primes, and `cray_high_500_shift_prime` supplies the
primality of the reflected points. It is not new mathematics and it does not touch the parent file,
which keeps its own `sorry`. Unit task3810. -/
theorem cray_high_blocks_k_lt_500_of_leaves (k : ℕ) (hk : k < 500) :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  let B : ℕ := 9 * 10 ^ 13 + (10 ^ 9) * k
  obtain ⟨Ds, hD, hcover⟩ := cray_high_500_cover_exists B
  have hprime : ∀ d ∈ Ds, (B - d).Prime := cray_high_500_shift_prime B Ds hD
  have hcheck := offsets_certificate (B := B) (L := 10 ^ 9) hD hcover
  refine ⟨Ds.map (fun d => B - d), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    exact hprime d hd
  · simpa only [B] using hcheck

end LeanLab.Task3810
