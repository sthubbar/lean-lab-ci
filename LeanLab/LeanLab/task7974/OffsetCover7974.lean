/-
The whole coverage half of Table 2 row 20: every even x at most 10 ^ 9 has a
prime small complement in the banded list of Table2Band200. This is the
statement of offset_cover in DtRS1998/Table2Band200Leaves.lean, character for
character, proved here with no open step at all.

The first 2000000 come from the four pilot windows window0 to window3 of
Table2Band200Windows0.lean, which are in-tree. The chunks 0 through 21 are the
closed chunk covers of Table2Band200Chunk0.lean to Table2Band200Chunk21.lean,
cited through Table2Band200Leaves as cover_chunk0 to cover_chunk21. The chunks
22 through 99 are proved in this folder as cover_chunk22_F7974 to
cover_chunk99_F7974, each by an eight window split of the chunk, because a
single Certificate294.offset_window call at the full 10 ^ 7 width of a chunk is
killed with exit 137 on this VM.

Table2Band200Leaves.lean is not edited: offset_cover there keeps its statement
and its dependence on the open chunk covers. This file is what a unit with
write access to that folder needs in order to discharge it in one line.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.ChunksA7974
import LeanLab.task7974.ChunksB7974
import LeanLab.task7974.ChunksC7974
import LeanLab.task7974.ChunksD17974
import LeanLab.task7974.ChunksD27974

namespace LeanLab.DtRS1998.OffsetCover7974

open LeanLab.DtRS1998.Table2Band200
open LeanLab.DtRS1998.ChunksA7974
open LeanLab.DtRS1998.ChunksB7974
open LeanLab.DtRS1998.ChunksC7974
open LeanLab.DtRS1998.ChunksD17974
open LeanLab.DtRS1998.ChunksD27974

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207 and Section 5.2 page 212, character for character the
statement of offset_cover: every even offset through 10 ^ 9 has a prime small
complement in the banded list. -/
theorem offset_cover_F7974 : ∀ x : ℕ, x ≤ 10 ^ 9 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx he
  by_cases h0 : x < 2000000
  · generalize hk : x / 500000 = k
    have hkle : k ≤ 3 := by omega
    interval_cases k
    · exact window0 x (by omega) (by omega) he
    · exact window1 x (by omega) (by omega) he
    · exact window2 x (by omega) (by omega) he
    · exact window3 x (by omega) (by omega) he
  · generalize hc : x / 10000000 = c
    have hcle : c ≤ 100 := by omega
    interval_cases c
    · exact cover_chunk0 x (by omega) (by omega) he
    · exact cover_chunk1 x (by omega) (by omega) he
    · exact cover_chunk2 x (by omega) (by omega) he
    · exact cover_chunk3 x (by omega) (by omega) he
    · exact cover_chunk4 x (by omega) (by omega) he
    · exact cover_chunk5 x (by omega) (by omega) he
    · exact cover_chunk6 x (by omega) (by omega) he
    · exact cover_chunk7 x (by omega) (by omega) he
    · exact cover_chunk8 x (by omega) (by omega) he
    · exact cover_chunk9 x (by omega) (by omega) he
    · exact cover_chunk10 x (by omega) (by omega) he
    · exact cover_chunk11 x (by omega) (by omega) he
    · exact cover_chunk12 x (by omega) (by omega) he
    · exact cover_chunk13 x (by omega) (by omega) he
    · exact cover_chunk14 x (by omega) (by omega) he
    · exact cover_chunk15 x (by omega) (by omega) he
    · exact cover_chunk16 x (by omega) (by omega) he
    · exact cover_chunk17 x (by omega) (by omega) he
    · exact cover_chunk18 x (by omega) (by omega) he
    · exact cover_chunk19 x (by omega) (by omega) he
    · exact cover_chunk20 x (by omega) (by omega) he
    · exact cover_chunk21 x (by omega) (by omega) he
    · exact cover_chunk22_F7974 x (by omega) (by omega) he
    · exact cover_chunk23_F7974 x (by omega) (by omega) he
    · exact cover_chunk24_F7974 x (by omega) (by omega) he
    · exact cover_chunk25_F7974 x (by omega) (by omega) he
    · exact cover_chunk26_F7974 x (by omega) (by omega) he
    · exact cover_chunk27_F7974 x (by omega) (by omega) he
    · exact cover_chunk28_F7974 x (by omega) (by omega) he
    · exact cover_chunk29_F7974 x (by omega) (by omega) he
    · exact cover_chunk30_F7974 x (by omega) (by omega) he
    · exact cover_chunk31_F7974 x (by omega) (by omega) he
    · exact cover_chunk32_F7974 x (by omega) (by omega) he
    · exact cover_chunk33_F7974 x (by omega) (by omega) he
    · exact cover_chunk34_F7974 x (by omega) (by omega) he
    · exact cover_chunk35_F7974 x (by omega) (by omega) he
    · exact cover_chunk36_F7974 x (by omega) (by omega) he
    · exact cover_chunk37_F7974 x (by omega) (by omega) he
    · exact cover_chunk38_F7974 x (by omega) (by omega) he
    · exact cover_chunk39_F7974 x (by omega) (by omega) he
    · exact cover_chunk40_F7974 x (by omega) (by omega) he
    · exact cover_chunk41_F7974 x (by omega) (by omega) he
    · exact cover_chunk42_F7974 x (by omega) (by omega) he
    · exact cover_chunk43_F7974 x (by omega) (by omega) he
    · exact cover_chunk44_F7974 x (by omega) (by omega) he
    · exact cover_chunk45_F7974 x (by omega) (by omega) he
    · exact cover_chunk46_F7974 x (by omega) (by omega) he
    · exact cover_chunk47_F7974 x (by omega) (by omega) he
    · exact cover_chunk48_F7974 x (by omega) (by omega) he
    · exact cover_chunk49_F7974 x (by omega) (by omega) he
    · exact cover_chunk50_F7974 x (by omega) (by omega) he
    · exact cover_chunk51_F7974 x (by omega) (by omega) he
    · exact cover_chunk52_F7974 x (by omega) (by omega) he
    · exact cover_chunk53_F7974 x (by omega) (by omega) he
    · exact cover_chunk54_F7974 x (by omega) (by omega) he
    · exact cover_chunk55_F7974 x (by omega) (by omega) he
    · exact cover_chunk56_F7974 x (by omega) (by omega) he
    · exact cover_chunk57_F7974 x (by omega) (by omega) he
    · exact cover_chunk58_F7974 x (by omega) (by omega) he
    · exact cover_chunk59_F7974 x (by omega) (by omega) he
    · exact cover_chunk60_F7974 x (by omega) (by omega) he
    · exact cover_chunk61_F7974 x (by omega) (by omega) he
    · exact cover_chunk62_F7974 x (by omega) (by omega) he
    · exact cover_chunk63_F7974 x (by omega) (by omega) he
    · exact cover_chunk64_F7974 x (by omega) (by omega) he
    · exact cover_chunk65_F7974 x (by omega) (by omega) he
    · exact cover_chunk66_F7974 x (by omega) (by omega) he
    · exact cover_chunk67_F7974 x (by omega) (by omega) he
    · exact cover_chunk68_F7974 x (by omega) (by omega) he
    · exact cover_chunk69_F7974 x (by omega) (by omega) he
    · exact cover_chunk70_F7974 x (by omega) (by omega) he
    · exact cover_chunk71_F7974 x (by omega) (by omega) he
    · exact cover_chunk72_F7974 x (by omega) (by omega) he
    · exact cover_chunk73_F7974 x (by omega) (by omega) he
    · exact cover_chunk74_F7974 x (by omega) (by omega) he
    · exact cover_chunk75_F7974 x (by omega) (by omega) he
    · exact cover_chunk76_F7974 x (by omega) (by omega) he
    · exact cover_chunk77_F7974 x (by omega) (by omega) he
    · exact cover_chunk78_F7974 x (by omega) (by omega) he
    · exact cover_chunk79_F7974 x (by omega) (by omega) he
    · exact cover_chunk80_F7974 x (by omega) (by omega) he
    · exact cover_chunk81_F7974 x (by omega) (by omega) he
    · exact cover_chunk82_F7974 x (by omega) (by omega) he
    · exact cover_chunk83_F7974 x (by omega) (by omega) he
    · exact cover_chunk84_F7974 x (by omega) (by omega) he
    · exact cover_chunk85_F7974 x (by omega) (by omega) he
    · exact cover_chunk86_F7974 x (by omega) (by omega) he
    · exact cover_chunk87_F7974 x (by omega) (by omega) he
    · exact cover_chunk88_F7974 x (by omega) (by omega) he
    · exact cover_chunk89_F7974 x (by omega) (by omega) he
    · exact cover_chunk90_F7974 x (by omega) (by omega) he
    · exact cover_chunk91_F7974 x (by omega) (by omega) he
    · exact cover_chunk92_F7974 x (by omega) (by omega) he
    · exact cover_chunk93_F7974 x (by omega) (by omega) he
    · exact cover_chunk94_F7974 x (by omega) (by omega) he
    · exact cover_chunk95_F7974 x (by omega) (by omega) he
    · exact cover_chunk96_F7974 x (by omega) (by omega) he
    · exact cover_chunk97_F7974 x (by omega) (by omega) he
    · exact cover_chunk98_F7974 x (by omega) (by omega) he
    · exact cover_chunk99_F7974 x (by omega) (by omega) he
    · exact cover_chunk99_F7974 x (by omega) (by omega) he

end LeanLab.DtRS1998.OffsetCover7974
