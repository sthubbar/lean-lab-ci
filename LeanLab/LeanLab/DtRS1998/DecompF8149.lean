/-
Decomposition for cover_chunk60, SPLIT for FREE-nv-15 task8149.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200. The target statement:
∀ x : ℕ, 600000000 ≤ x → x ≤ 609999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: window 1200 covers the even offsets 600000000 through 600499998. -/
theorem leaf_window1200 : ∀ x : ℕ, 600000000 ≤ x → x ≤ 600499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1201 covers the even offsets 600500000 through 600999998. -/
theorem leaf_window1201 : ∀ x : ℕ, 600500000 ≤ x → x ≤ 600999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1202 covers the even offsets 601000000 through 601499998. -/
theorem leaf_window1202 : ∀ x : ℕ, 601000000 ≤ x → x ≤ 601499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1203 covers the even offsets 601500000 through 601999998. -/
theorem leaf_window1203 : ∀ x : ℕ, 601500000 ≤ x → x ≤ 601999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1204 covers the even offsets 602000000 through 602499998. -/
theorem leaf_window1204 : ∀ x : ℕ, 602000000 ≤ x → x ≤ 602499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1205 covers the even offsets 602500000 through 602999998. -/
theorem leaf_window1205 : ∀ x : ℕ, 602500000 ≤ x → x ≤ 602999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1206 covers the even offsets 603000000 through 603499998. -/
theorem leaf_window1206 : ∀ x : ℕ, 603000000 ≤ x → x ≤ 603499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1207 covers the even offsets 603500000 through 603999998. -/
theorem leaf_window1207 : ∀ x : ℕ, 603500000 ≤ x → x ≤ 603999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1208 covers the even offsets 604000000 through 604499998. -/
theorem leaf_window1208 : ∀ x : ℕ, 604000000 ≤ x → x ≤ 604499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1209 covers the even offsets 604500000 through 604999998. -/
theorem leaf_window1209 : ∀ x : ℕ, 604500000 ≤ x → x ≤ 604999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1210 covers the even offsets 605000000 through 605499998. -/
theorem leaf_window1210 : ∀ x : ℕ, 605000000 ≤ x → x ≤ 605499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1211 covers the even offsets 605500000 through 605999998. -/
theorem leaf_window1211 : ∀ x : ℕ, 605500000 ≤ x → x ≤ 605999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1212 covers the even offsets 606000000 through 606499998. -/
theorem leaf_window1212 : ∀ x : ℕ, 606000000 ≤ x → x ≤ 606499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1213 covers the even offsets 606500000 through 606999998. -/
theorem leaf_window1213 : ∀ x : ℕ, 606500000 ≤ x → x ≤ 606999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1214 covers the even offsets 607000000 through 607499998. -/
theorem leaf_window1214 : ∀ x : ℕ, 607000000 ≤ x → x ≤ 607499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1215 covers the even offsets 607500000 through 607999998. -/
theorem leaf_window1215 : ∀ x : ℕ, 607500000 ≤ x → x ≤ 607999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1216 covers the even offsets 608000000 through 608499998. -/
theorem leaf_window1216 : ∀ x : ℕ, 608000000 ≤ x → x ≤ 608499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1217 covers the even offsets 608500000 through 608999998. -/
theorem leaf_window1217 : ∀ x : ℕ, 608500000 ≤ x → x ≤ 608999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1218 covers the even offsets 609000000 through 609499998. -/
theorem leaf_window1218 : ∀ x : ℕ, 609000000 ≤ x → x ≤ 609499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: window 1219 covers the even offsets 609500000 through 609999998. -/
theorem leaf_window1219 : ∀ x : ℕ, 609500000 ≤ x → x ≤ 609999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly theorem for cover_chunk60_F8149: every even offset from 600000000
through 609999998 has a prime small complement in the banded list.
Union of the 20 leaf windows above. -/
theorem cover_chunk60_F8149 : ∀ x : ℕ, 600000000 ≤ x → x ≤ 609999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x / 500000 = x / 500000 := rfl
  generalize hk : x / 500000 = k
  have h2 : 1200 ≤ k := by
    omega
  have h3 : k ≤ 1219 := by
    omega
  interval_cases k <;> norm_num at hk ⊢ <;>
    (try omega) <;>
    (try
      {
        constructor <;> (try omega) <;>
        (try
          {
            exact leaf_window1200 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1201 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1202 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1203 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1204 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1205 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1206 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1207 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1208 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1209 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1210 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1211 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1212 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1213 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1214 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1215 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1216 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1217 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1218 x (by omega) (by omega) he
          }) <;>
        (try
          {
            exact leaf_window1219 x (by omega) (by omega) he
          })
      })

end LeanLab.DtRS1998.Table2Band200