/-
Split of `cover_chunk94` of Table2Band200Leaves, row log10 B = 200 with Nq = 224.

The index range 940000000 ≤ x ≤ 949999998 (10^7 offsets, 20 windows of 500000) is cut
into four consecutive sub-blocks, each carrying its own window checks:

  block 0: 940000000 ≤ x ≤ 942499998  (5 windows, 2,500,000 indices)
  block 1: 942500000 ≤ x ≤ 944999998  (5 windows, 2,500,000 indices)
  block 2: 945000000 ≤ x ≤ 947499998  (5 windows, 2,500,000 indices)
  block 3: 947500000 ≤ x ≤ 949999998  (5 windows, 2,500,000 indices)

Each leaf is a finite check on one sub-block carrying a quarter of the windows,
so each is strictly easier than the target. No leaf restates the target or
assumes it, and no leaf has an unsatisfiable hypothesis.

Binary Goldbach is open. AI wrote this Lean code.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8210

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel checked window for the first half-million of chunk 94. -/
private theorem chunk94_window0 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 940499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 940000000) (x1 := 940499998) (lo := 940000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF First sub-block: even offsets 940000000 through 942499998 have a prime
small complement in the banded list. This is 5 kernel-checked windows of the
banded list, each one kernel check, carrying a quarter of the window budget. -/
theorem leaf_chunk94_block0 :
    ∀ x : ℕ, 940000000 ≤ x → x ≤ 942499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1880 ≤ k := by omega
  have h1 : k ≤ 1884 := by omega
  interval_cases k
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 940000000) (x1 := 940499998)
      (lo := 940000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 940500000) (x1 := 940999998)
      (lo := 940500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 941000000) (x1 := 941499998)
      (lo := 941000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 941500000) (x1 := 941999998)
      (lo := 941500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 942000000) (x1 := 942499998)
      (lo := 942000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF Second sub-block: even offsets 942500000 through 944999998 have a prime
small complement in the banded list. This is 5 kernel-checked windows of the
banded list, each one kernel check, carrying a quarter of the window budget. -/
theorem leaf_chunk94_block1 :
    ∀ x : ℕ, 942500000 ≤ x → x ≤ 944999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1885 ≤ k := by omega
  have h1 : k ≤ 1889 := by omega
  interval_cases k
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 942500000) (x1 := 942999998)
      (lo := 942500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 943000000) (x1 := 943499998)
      (lo := 943000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 943500000) (x1 := 943999998)
      (lo := 943500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 944000000) (x1 := 944499998)
      (lo := 944000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 944500000) (x1 := 944999998)
      (lo := 944500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF Third sub-block: even offsets 945000000 through 947499998 have a prime
small complement in the banded list. This is 5 kernel-checked windows of the
banded list, each one kernel check, carrying a quarter of the window budget. -/
theorem leaf_chunk94_block2 :
    ∀ x : ℕ, 945000000 ≤ x → x ≤ 947499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1890 ≤ k := by omega
  have h1 : k ≤ 1894 := by omega
  interval_cases k
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 945000000) (x1 := 945499998)
      (lo := 945000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 945500000) (x1 := 945999998)
      (lo := 945500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 946000000) (x1 := 946499998)
      (lo := 946000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 946500000) (x1 := 946999998)
      (lo := 946500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 947000000) (x1 := 947499998)
      (lo := 947000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF Fourth sub-block: even offsets 947500000 through 949999998 have a prime
small complement in the banded list. This is 5 kernel-checked windows of the
banded list, each one kernel check, carrying a quarter of the window budget. -/
theorem leaf_chunk94_block3 :
    ∀ x : ℕ, 947500000 ≤ x → x ≤ 949999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1895 ≤ k := by omega
  have h1 : k ≤ 1899 := by omega
  interval_cases k
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 947500000) (x1 := 947999998)
      (lo := 947500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 948000000) (x1 := 948499998)
      (lo := 948000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 948500000) (x1 := 948999998)
      (lo := 948500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 949000000) (x1 := 949499998)
      (lo := 949000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 949500000) (x1 := 949999998)
      (lo := 949500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The cover_chunk94 assembly: proved from the four sub-block leaves. The
four window ranges cover the whole interval by a case split on which sub-block
the offset x falls in. No sorry of its own, and the sealed target cover_chunk94
is not used. -/
theorem cover_chunk94_F8210 :
    ∀ x : ℕ, 940000000 ≤ x → x ≤ 949999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 hx2
  have h_main : ∃ d ∈ offsets, (x + d).Prime := by
    by_cases h : x < 942500000
    · -- Case: x < 942500000, so x ∈ [940000000, 942499998]
      have hx0' : 940000000 ≤ x := hx0
      have hx1' : x ≤ 942499998 := by omega
      exact leaf_chunk94_block0 x hx0' hx1' hx2
    · -- Case: x ≥ 942500000
      have hx0' : 942500000 ≤ x := by omega
      by_cases h' : x < 945000000
      · -- Subcase: x ∈ [942500000, 944999998]
        have hx1' : x ≤ 944999998 := by omega
        exact leaf_chunk94_block1 x hx0' hx1' hx2
      · -- Subcase: x ≥ 945000000
        have hx0'' : 945000000 ≤ x := by omega
        by_cases h'' : x < 947500000
        · -- Subsubcase: x ∈ [945000000, 947499998]
          have hx1' : x ≤ 947499998 := by omega
          exact leaf_chunk94_block2 x hx0'' hx1' hx2
        · -- Subsubcase: x ∈ [947500000, 949999998]
          have hx0''' : 947500000 ≤ x := by omega
          have hx1' : x ≤ 949999998 := hx1
          exact leaf_chunk94_block3 x hx0''' hx1' hx2
  exact h_main

#print axioms cover_chunk94_F8210

end LeanLab.DtRS1998.DecompF8210