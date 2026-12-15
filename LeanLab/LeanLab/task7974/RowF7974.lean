/-
Table 2 page 214 row 200, in the exact form of the named hypothesis row
DQ3.Table2RowCert (10 ^ (10 * 20)) (nqTable2 20), with the single
phase-two primality input left as an explicit hypothesis.

The in-tree theorem table2_row_20_banded in DtRS1998/Table2Band200Leaves.lean is
  refine (qs, length_le, candidate_primes, offsets_certificate ... offset_cover)
so its only inputs are the length bound, the primality of the 185 entries of qs,
and the coverage of every even offset through 10 ^ 9. The first is in-tree and
decided by kernel, the second is the wall (185 numbers of 200 digits, certified
outside Lean by PARI ECPP, and no certificate format in the tree), and the third
is proved here as offset_cover_F7974. So this theorem is the whole row with the
wall named once: everything except candidate_primes is discharged.

Note that the hypothesis is a genuine hypothesis of the theorem, not an open step, so
this declaration itself carries no sorryAx.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.OffsetCover7974

namespace LeanLab.DtRS1998.RowF7974

open LeanLab.DtRS1998.Table2Band200
open LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- P0037 Table 2 page 214 row 200: the certificate for the band at 10 ^ 200, from
the primality of the 185 entries of qs alone. Character for character the
statement of table2_row_20_banded, with candidate_primes as a hypothesis. -/
theorem table2_row_20_F7974 (h : ∀ q ∈ qs, q.Prime) :
    LeanLab.DtRS1998.DQ3.Table2RowCert (10 ^ (10 * 20)) (nqTable2 20) := by
  refine ⟨qs, length_le, h, ?_⟩
  exact LeanLab.DtRS1998.Certificate294.offsets_certificate (B := 10 ^ 200) (L := 10 ^ 9)
    (fun d hd => le_trans (offset_bounds d hd).2 (by norm_num))
    LeanLab.DtRS1998.OffsetCover7974.offset_cover_F7974

end LeanLab.DtRS1998.RowF7974
