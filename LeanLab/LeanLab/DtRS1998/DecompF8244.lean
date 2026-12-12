/-
SPLIT of window1564_part2 from DecompF7960.lean, FREE-nv-4 task8244.
The window covers even offsets 782200000 through 782299998. This file cuts
that interval into two consecutive leaves of 50000 each. Each leaf is one
shifted-bitmap certificate, and the assembly selects the applicable leaf.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF7960

namespace LeanLab.DtRS1998.DecompF8244

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First step of the window split. Every even offset from 782200000
through 782249998 has a prime small complement in the banded list. -/
theorem window1564_part2_left :
    ∀ x : ℕ, 782200000 ≤ x → x ≤ 782249998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 782200000) (x1 := 782249998) (lo := 782200189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Second step of the window split. Every even offset from 782250000
through 782299998 has a prime small complement in the banded list. -/
theorem window1564_part2_right :
    ∀ x : ℕ, 782250000 ≤ x → x ≤ 782299998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window
    (x0 := 782250000) (x1 := 782299998) (lo := 782250189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split. The two consecutive leaves cover every even offset
from 782200000 through 782299998. -/
theorem window1564_part2_F8244 : ∀ x : ℕ, 782200000 ≤ x → x ≤ 782299998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases hmid : x ≤ 782249998
  · exact window1564_part2_left x hlo hmid he
  · exact window1564_part2_right x (by omega) hhi he

-- Small instances at the lower endpoint of each leaf.
#eval offsets.any (fun d => decide ((782200000 + d).Prime))
#eval offsets.any (fun d => decide ((782250000 + d).Prime))

#print axioms window1564_part2_left
#print axioms window1564_part2_right
#print axioms window1564_part2_F8244

end LeanLab.DtRS1998.DecompF8244
