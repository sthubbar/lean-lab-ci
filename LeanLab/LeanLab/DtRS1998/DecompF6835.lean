/-
SPLIT of cover_chunk95 for FREE-nv-1 task6835.
AI wrote the Lean code. Binary Goldbach is open.
The target theorem cover_chunk95 in Table2Band200Leaves asks: every even x
with 950000000 <= x <= 959999998 has some d in offsets with x + d prime.

This file splits the range into 20 consecutive windows of length 500000,
window k covering the even offsets 950000000 + 500000 * (k - 1900) through
950000000 + 500000 * (k - 1900) + 499998, for k = 1900, ..., 1919. Each
leaf is one window, strictly smaller than the whole range, and the assembly
cover_chunk95_F6835 covers the full range as the union of the 20 windows.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6835

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

/-- LEAF. Window 1900 of the split range: every even offset from 950000000
through 950499998 has a prime small complement in the banded list. This is
one twentieth of the target range, one kernel check. -/
theorem leaf_w1900 : ∀ x : ℕ, 950000000 ≤ x → x ≤ 950499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 950000000) (x1 := 950499998) (lo := 950000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Window 1901 of the split range: every even offset from 950500000
through 950999998 has a prime small complement in the banded list. -/
theorem leaf_w1901 : ∀ x : ℕ, 950500000 ≤ x → x ≤ 950999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1902 of the split range: every even offset from 951000000
through 951499998 has a prime small complement in the banded list. -/
theorem leaf_w1902 : ∀ x : ℕ, 951000000 ≤ x → x ≤ 951499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1903 of the split range: every even offset from 951500000
through 951999998 has a prime small complement in the banded list. -/
theorem leaf_w1903 : ∀ x : ℕ, 951500000 ≤ x → x ≤ 951999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1904 of the split range: every even offset from 952000000
through 952499998 has a prime small complement in the banded list. -/
theorem leaf_w1904 : ∀ x : ℕ, 952000000 ≤ x → x ≤ 952499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1905 of the split range: every even offset from 952500000
through 952999998 has a prime small complement in the banded list. -/
theorem leaf_w1905 : ∀ x : ℕ, 952500000 ≤ x → x ≤ 952999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1906 of the split range: every even offset from 953000000
through 953499998 has a prime small complement in the banded list. -/
theorem leaf_w1906 : ∀ x : ℕ, 953000000 ≤ x → x ≤ 953499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1907 of the split range: every even offset from 953500000
through 953999998 has a prime small complement in the banded list. -/
theorem leaf_w1907 : ∀ x : ℕ, 953500000 ≤ x → x ≤ 953999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1908 of the split range: every even offset from 954000000
through 954499998 has a prime small complement in the banded list. -/
theorem leaf_w1908 : ∀ x : ℕ, 954000000 ≤ x → x ≤ 954499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1909 of the split range: every even offset from 954500000
through 954999998 has a prime small complement in the banded list. -/
theorem leaf_w1909 : ∀ x : ℕ, 954500000 ≤ x → x ≤ 954999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1910 of the split range: every even offset from 955000000
through 955499998 has a prime small complement in the banded list. -/
theorem leaf_w1910 : ∀ x : ℕ, 955000000 ≤ x → x ≤ 955499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1911 of the split range: every even offset from 955500000
through 955999998 has a prime small complement in the banded list. -/
theorem leaf_w1911 : ∀ x : ℕ, 955500000 ≤ x → x ≤ 955999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1912 of the split range: every even offset from 956000000
through 956499998 has a prime small complement in the banded list. -/
theorem leaf_w1912 : ∀ x : ℕ, 956000000 ≤ x → x ≤ 956499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1913 of the split range: every even offset from 956500000
through 956999998 has a prime small complement in the banded list. -/
theorem leaf_w1913 : ∀ x : ℕ, 956500000 ≤ x → x ≤ 956999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1914 of the split range: every even offset from 957000000
through 957499998 has a prime small complement in the banded list. -/
theorem leaf_w1914 : ∀ x : ℕ, 957000000 ≤ x → x ≤ 957499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1915 of the split range: every even offset from 957500000
through 957999998 has a prime small complement in the banded list. -/
theorem leaf_w1915 : ∀ x : ℕ, 957500000 ≤ x → x ≤ 957999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1916 of the split range: every even offset from 958000000
through 958499998 has a prime small complement in the banded list. -/
theorem leaf_w1916 : ∀ x : ℕ, 958000000 ≤ x → x ≤ 958499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1917 of the split range: every even offset from 958500000
through 958999998 has a prime small complement in the banded list. -/
theorem leaf_w1917 : ∀ x : ℕ, 958500000 ≤ x → x ≤ 958999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1918 of the split range: every even offset from 959000000
through 959499998 has a prime small complement in the banded list. -/
theorem leaf_w1918 : ∀ x : ℕ, 959000000 ≤ x → x ≤ 959499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Window 1919 of the split range: every even offset from 959500000
through 959999998 has a prime small complement in the banded list. -/
theorem leaf_w1919 : ∀ x : ℕ, 959500000 ≤ x → x ≤ 959999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- The full target range, proved from the 20 window leaves: write
k = x / 500000, so k runs from 1900 to 1919, and each case is one leaf. -/
theorem cover_chunk95_F6835 : ∀ x : ℕ, 950000000 ≤ x → x ≤ 959999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1900 ≤ k := by omega
  have h2 : k ≤ 1919 := by omega
  interval_cases k
  · exact leaf_w1900 x (by omega) (by omega) he
  · exact leaf_w1901 x (by omega) (by omega) he
  · exact leaf_w1902 x (by omega) (by omega) he
  · exact leaf_w1903 x (by omega) (by omega) he
  · exact leaf_w1904 x (by omega) (by omega) he
  · exact leaf_w1905 x (by omega) (by omega) he
  · exact leaf_w1906 x (by omega) (by omega) he
  · exact leaf_w1907 x (by omega) (by omega) he
  · exact leaf_w1908 x (by omega) (by omega) he
  · exact leaf_w1909 x (by omega) (by omega) he
  · exact leaf_w1910 x (by omega) (by omega) he
  · exact leaf_w1911 x (by omega) (by omega) he
  · exact leaf_w1912 x (by omega) (by omega) he
  · exact leaf_w1913 x (by omega) (by omega) he
  · exact leaf_w1914 x (by omega) (by omega) he
  · exact leaf_w1915 x (by omega) (by omega) he
  · exact leaf_w1916 x (by omega) (by omega) he
  · exact leaf_w1917 x (by omega) (by omega) he
  · exact leaf_w1918 x (by omega) (by omega) he
  · exact leaf_w1919 x (by omega) (by omega) he

end LeanLab.DtRS1998.DecompF6835
