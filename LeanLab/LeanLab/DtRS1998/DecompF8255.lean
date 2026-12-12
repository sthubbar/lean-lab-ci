/-
SPLIT of window1564_part4 from DecompF7960.lean, FREE-nv-6 task8255.
The interval of even offsets from 782400000 through 782499998 is cut into five
consecutive windows of width 20000. Each window has a shifted-bitmap certificate.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF7960

namespace LeanLab.DtRS1998.DecompF8255

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First step of the five-window split. Every even offset from 782400000
through 782419998 has a prime small complement in the banded list. -/
theorem leaf_window1564_part4_1 :
    ∀ x : ℕ, 782400000 ≤ x → x ≤ 782419998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (782400000 ≤ 782400000 ∧ 782400000 ≤ 782419998 ∧ 2 ∣ 782400000)

/-- LEAF: Second step of the five-window split. Every even offset from 782420000
through 782439998 has a prime small complement in the banded list. -/
theorem leaf_window1564_part4_2 :
    ∀ x : ℕ, 782420000 ≤ x → x ≤ 782439998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (782420000 ≤ 782420000 ∧ 782420000 ≤ 782439998 ∧ 2 ∣ 782420000)

/-- LEAF: Third step of the five-window split. Every even offset from 782440000
through 782459998 has a prime small complement in the banded list. -/
theorem leaf_window1564_part4_3 :
    ∀ x : ℕ, 782440000 ≤ x → x ≤ 782459998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (782440000 ≤ 782440000 ∧ 782440000 ≤ 782459998 ∧ 2 ∣ 782440000)

/-- LEAF: Fourth step of the five-window split. Every even offset from 782460000
through 782479998 has a prime small complement in the banded list. -/
theorem leaf_window1564_part4_4 :
    ∀ x : ℕ, 782460000 ≤ x → x ≤ 782479998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (782460000 ≤ 782460000 ∧ 782460000 ≤ 782479998 ∧ 2 ∣ 782460000)

/-- LEAF: Fifth step of the five-window split. Every even offset from 782480000
through 782499998 has a prime small complement in the banded list. -/
theorem leaf_window1564_part4_5 :
    ∀ x : ℕ, 782480000 ≤ x → x ≤ 782499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

#eval decide (782480000 ≤ 782480000 ∧ 782480000 ≤ 782499998 ∧ 2 ∣ 782480000)

/-- Assembly of the five consecutive certificate windows. -/
theorem window1564_part4_F8255 : ∀ x : ℕ, 782400000 ≤ x → x ≤ 782499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 782419998
  · exact leaf_window1564_part4_1 x hlo h1 he
  · by_cases h2 : x ≤ 782439998
    · exact leaf_window1564_part4_2 x (by omega) h2 he
    · by_cases h3 : x ≤ 782459998
      · exact leaf_window1564_part4_3 x (by omega) h3 he
      · by_cases h4 : x ≤ 782479998
        · exact leaf_window1564_part4_4 x (by omega) h4 he
        · exact leaf_window1564_part4_5 x (by omega) hhi he

#print axioms window1564_part4_F8255

end LeanLab.DtRS1998.DecompF8255
