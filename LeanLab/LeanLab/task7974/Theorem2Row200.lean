/-
P0037 Theorem 2 page 206, second family, for the row log10 B = 200, from the
primality of the 185 entry banded list alone.

Task71Paper.IntervalSum B L is the paper's assertion that every even e with
B <= e <= B + L is a sum of two primes, and Decomp121bSecond proves it from a
Table2RowCert. RowF7974.table2_row_20_F7974 supplies that certificate for
B = 10 ^ 200 and L = 10 ^ 9 with its primality input explicit, so this is the
paper's Theorem 2 for row 200 with one hypothesis: the 185 entries of qs near
10 ^ 200 are prime. That hypothesis is true (audited with sympy) and is the wall
of this folder: no ECPP in the tree, and Pocklington needs a factored part over
10 ^ 115.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.task7974.RowF7974
import LeanLab.DtRS1998.Decomp121bSecond

namespace LeanLab.DtRS1998.Theorem2Row200F7974

open LeanLab.DtRS1998.Table2Band200
open LeanLab.DtRS1998.DQ3
open LeanLab Task71.Paper

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- P0037 Theorem 2 page 206, second family, row log10 B = 200: every even e with
10 ^ 200 <= e <= 10 ^ 200 + 10 ^ 9 is a sum of two primes, from the primality of
the 185 entries of qs. -/
theorem second_family_row200_F7974 (h : ∀ q ∈ qs, q.Prime) :
    LeanLab.DtRS1998.Task71.Paper.IntervalSum (10 ^ (10 * 20)) (10 ^ 9) := by
  obtain ⟨qs', _hlen, hq, hc⟩ := LeanLab.DtRS1998.RowF7974.table2_row_20_F7974 h
  exact LeanLab.DtRS1998.Decomp121bSecond.interval_of_table2_certificate
    (LeanLab.DtRS1998.Decomp121bSecond.table2_base_even 20 (by omega)) hq hc

end LeanLab.DtRS1998.Theorem2Row200F7974
