/-
SPLIT of window1573 from DecompF6817.lean, FREE-nv-13 task7974.
The window covers even offsets 786500000 through 786999998, split into
four quarter windows of width 125000. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817

namespace LeanLab.DtRS1998.DecompF7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First step of the window 1573 split: every even offset from
786500000 through 786624998 has a prime small complement in the banded list. -/
theorem leaf1573_q0 : ∀ x : ℕ, 786500000 ≤ x → x ≤ 786624998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Second step of the window 1573 split: every even offset from
786625000 through 786749998 has a prime small complement in the banded list. -/
theorem leaf1573_q1 : ∀ x : ℕ, 786625000 ≤ x → x ≤ 786749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Third step of the window 1573 split: every even offset from
786750000 through 786874998 has a prime small complement in the banded list. -/
theorem leaf1573_q2 : ∀ x : ℕ, 786750000 ≤ x → x ≤ 786874998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF. Fourth step of the window 1573 split: every even offset from
786875000 through 786999998 has a prime small complement in the banded list. -/
theorem leaf1573_q3 : ∀ x : ℕ, 786875000 ≤ x → x ≤ 786999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of window1573 from the four quarter-window leaves above. -/
theorem window1573_F7974 : ∀ x : ℕ, 786500000 ≤ x → x ≤ 786999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : x ≤ 786624998 ∨
      (786625000 ≤ x ∧ x ≤ 786749998) ∨
      (786750000 ≤ x ∧ x ≤ 786874998) ∨
      (786875000 ≤ x ∧ x ≤ 786999998) := by
    omega
  rcases hcases with hcase | hcase | hcase | hcase
  · exact leaf1573_q0 x hlo hcase he
  · exact leaf1573_q1 x hcase.1 hcase.2 he
  · exact leaf1573_q2 x hcase.1 hcase.2 he
  · exact leaf1573_q3 x hcase.1 hcase.2 he

end LeanLab.DtRS1998.DecompF7974
