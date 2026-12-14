/-
SPLIT of window1562 from DecompF6817.lean, FREE-nv-15 task7954.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 781000000 through
781499998.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817
import LeanLab.DtRS1998.Table2Band200Data
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.DecompF7954

open LeanLab.DtRS1998.Table2Band200
open LeanLab.DtRS1998.Certificate294

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: 2 ≤ 781000189, the lower bound condition for the shifted window. -/
theorem leaf_lo_bound : 2 ≤ (781000189 : ℕ) := by norm_num

/-- LEAF: 781000189 + 899349 ≤ B2, the upper bound condition for the shifted window
where B2 = 31700² = 1004890000. -/
theorem leaf_window_bound : 781000189 + 899349 ≤ LeanLab.Verifications.Top50.Bits.B2 := by
  norm_num [LeanLab.Verifications.Top50.Bits.B2]

/-- LEAF: For every d in the offsets list, 781000189 ≤ 781000000 + d. This uses the
fact that every offset d ≥ 189. -/
theorem leaf_offsets_ge_lo : ∀ d ∈ offsets, 781000189 ≤ 781000000 + d := by
  intro d hd
  have h := (offset_bounds d hd).1
  omega

/-- LEAF: The kernel bitmap equality for the window [781000000, 781499998] with
shifted bitmap parameters lo = 781000189, W = 899349. This is the main computational
check that the shifted prime bitmap covers all even offsets in the window. -/
theorem leaf_bitmap_eq :
    (LeanLab.Verifications.Top50.Bits.wem 0 0 (781499998 - 781000000) &&&
     LeanLab.DtRS1998.gmR (LeanLab.Verifications.Top50.Bits.wpm2 781000189 899349)
       (offsets.map (fun d => 781000000 + d - 781000189))
     ) = LeanLab.Verifications.Top50.Bits.wem 0 0 (781499998 - 781000000) := by
  decide +kernel

/-- Assembly theorem: every even x from 781000000 to 781499998 has a prime small
complement in the banded list. Proved from the four LEAF lemmas above. -/
theorem window1562_F7954 : ∀ x : ℕ, 781000000 ≤ x → x ≤ 781499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h₁ : 2 ≤ (781000189 : ℕ) := leaf_lo_bound
  have h₂ : 781000189 + 899349 ≤ LeanLab.Verifications.Top50.Bits.B2 := leaf_window_bound
  have h₃ : ∀ d ∈ offsets, 781000189 ≤ 781000000 + d := leaf_offsets_ge_lo
  have h₄ : (LeanLab.Verifications.Top50.Bits.wem 0 0 (781499998 - 781000000) &&&
      LeanLab.DtRS1998.gmR (LeanLab.Verifications.Top50.Bits.wpm2 781000189 899349)
        (offsets.map (fun d => 781000000 + d - 781000189))
      ) = LeanLab.Verifications.Top50.Bits.wem 0 0 (781499998 - 781000000) := leaf_bitmap_eq
  have h₅ : ∃ d ∈ offsets, (x + d).Prime := by
    have h₆ : ∃ d ∈ offsets, (x + d).Prime :=
      Certificate294.offset_window
        (x0 := 781000000)
        (x1 := 781499998)
        (lo := 781000189)
        (W := 899349)
        (Ds := offsets)
        h₁
        h₂
        h₃
        h₄
        hx0
        hx1
        (Nat.dvd_sub he (by norm_num))
    exact h₆
  exact h₅

end LeanLab.DtRS1998.DecompF7954