/-
SPLIT of cover_chunk96 for FREE-nv-13 task8215.
AI wrote this Lean code. Binary Goldbach is open.

The target theorem cover_chunk96 in Table2Band200Leaves asks for a proof that every
even offset from 960000000 through 969999998 has a prime small complement in the
banded list. This is 9999998 range (roughly 10 million), which is proved by 20
kernel-checked windows of 500000 each.

This file splits the index domain into five consecutive blocks, each covering
2 million (4 windows), so each leaf is strictly easier than the target.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8215

open LeanLab LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false


/-- Window 1920: even offsets 960000000 through 960499998, from the shifted prime bitmap. -/
private theorem win96_1920 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 960499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 960000000) (x1 := 960499998) (lo := 960000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1921: even offsets 960500000 through 960999998, from the shifted prime bitmap. -/
private theorem win96_1921 : ∀ x : ℕ, 960500000 ≤ x → x ≤ 960999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 960500000) (x1 := 960999998) (lo := 960500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1922: even offsets 961000000 through 961499998, from the shifted prime bitmap. -/
private theorem win96_1922 : ∀ x : ℕ, 961000000 ≤ x → x ≤ 961499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 961000000) (x1 := 961499998) (lo := 961000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1923: even offsets 961500000 through 961999998, from the shifted prime bitmap. -/
private theorem win96_1923 : ∀ x : ℕ, 961500000 ≤ x → x ≤ 961999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 961500000) (x1 := 961999998) (lo := 961500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1924: even offsets 962000000 through 962499998, from the shifted prime bitmap. -/
private theorem win96_1924 : ∀ x : ℕ, 962000000 ≤ x → x ≤ 962499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 962000000) (x1 := 962499998) (lo := 962000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1925: even offsets 962500000 through 962999998, from the shifted prime bitmap. -/
private theorem win96_1925 : ∀ x : ℕ, 962500000 ≤ x → x ≤ 962999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 962500000) (x1 := 962999998) (lo := 962500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1926: even offsets 963000000 through 963499998, from the shifted prime bitmap. -/
private theorem win96_1926 : ∀ x : ℕ, 963000000 ≤ x → x ≤ 963499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 963000000) (x1 := 963499998) (lo := 963000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1927: even offsets 963500000 through 963999998, from the shifted prime bitmap. -/
private theorem win96_1927 : ∀ x : ℕ, 963500000 ≤ x → x ≤ 963999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 963500000) (x1 := 963999998) (lo := 963500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1928: even offsets 964000000 through 964499998, from the shifted prime bitmap. -/
private theorem win96_1928 : ∀ x : ℕ, 964000000 ≤ x → x ≤ 964499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 964000000) (x1 := 964499998) (lo := 964000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1929: even offsets 964500000 through 964999998, from the shifted prime bitmap. -/
private theorem win96_1929 : ∀ x : ℕ, 964500000 ≤ x → x ≤ 964999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 964500000) (x1 := 964999998) (lo := 964500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1930: even offsets 965000000 through 965499998, from the shifted prime bitmap. -/
private theorem win96_1930 : ∀ x : ℕ, 965000000 ≤ x → x ≤ 965499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 965000000) (x1 := 965499998) (lo := 965000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1931: even offsets 965500000 through 965999998, from the shifted prime bitmap. -/
private theorem win96_1931 : ∀ x : ℕ, 965500000 ≤ x → x ≤ 965999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 965500000) (x1 := 965999998) (lo := 965500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1932: even offsets 966000000 through 966499998, from the shifted prime bitmap. -/
private theorem win96_1932 : ∀ x : ℕ, 966000000 ≤ x → x ≤ 966499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 966000000) (x1 := 966499998) (lo := 966000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1933: even offsets 966500000 through 966999998, from the shifted prime bitmap. -/
private theorem win96_1933 : ∀ x : ℕ, 966500000 ≤ x → x ≤ 966999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 966500000) (x1 := 966999998) (lo := 966500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1934: even offsets 967000000 through 967499998, from the shifted prime bitmap. -/
private theorem win96_1934 : ∀ x : ℕ, 967000000 ≤ x → x ≤ 967499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 967000000) (x1 := 967499998) (lo := 967000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1935: even offsets 967500000 through 967999998, from the shifted prime bitmap. -/
private theorem win96_1935 : ∀ x : ℕ, 967500000 ≤ x → x ≤ 967999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 967500000) (x1 := 967999998) (lo := 967500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1936: even offsets 968000000 through 968499998, from the shifted prime bitmap. -/
private theorem win96_1936 : ∀ x : ℕ, 968000000 ≤ x → x ≤ 968499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 968000000) (x1 := 968499998) (lo := 968000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1937: even offsets 968500000 through 968999998, from the shifted prime bitmap. -/
private theorem win96_1937 : ∀ x : ℕ, 968500000 ≤ x → x ≤ 968999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 968500000) (x1 := 968999998) (lo := 968500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1938: even offsets 969000000 through 969499998, from the shifted prime bitmap. -/
private theorem win96_1938 : ∀ x : ℕ, 969000000 ≤ x → x ≤ 969499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 969000000) (x1 := 969499998) (lo := 969000189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1939: even offsets 969500000 through 969999998, from the shifted prime bitmap. -/
private theorem win96_1939 : ∀ x : ℕ, 969500000 ≤ x → x ≤ 969999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 969500000) (x1 := 969999998) (lo := 969500189)
    (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: First sub-block of cover_chunk96: even offsets 960000000 through
961999998 (windows 960 to 963). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block0 :
    ∀ x : ℕ, 960000000 ≤ x → x ≤ 961999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 960499998
  · exact win96_1920 x hlo h0 he
  · have h0q : 960500000 ≤ x := by omega
    by_cases h1 : x ≤ 960999998
    · exact win96_1921 x (by omega) h1 he
    · have h1q : 961000000 ≤ x := by omega
      by_cases h2 : x ≤ 961499998
      · exact win96_1922 x (by omega) h2 he
      · have h2q : 961500000 ≤ x := by omega
        exact win96_1923 x (by omega) hhi he
/-- LEAF: Second sub-block of cover_chunk96: even offsets 962000000 through
963999998 (windows 964 to 967). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block1 :
    ∀ x : ℕ, 962000000 ≤ x → x ≤ 963999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 962499998
  · exact win96_1924 x hlo h0 he
  · have h0q : 962500000 ≤ x := by omega
    by_cases h1 : x ≤ 962999998
    · exact win96_1925 x (by omega) h1 he
    · have h1q : 963000000 ≤ x := by omega
      by_cases h2 : x ≤ 963499998
      · exact win96_1926 x (by omega) h2 he
      · have h2q : 963500000 ≤ x := by omega
        exact win96_1927 x (by omega) hhi he
/-- LEAF: Third sub-block of cover_chunk96: even offsets 964000000 through
965999998 (windows 968 to 971). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block2 :
    ∀ x : ℕ, 964000000 ≤ x → x ≤ 965999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 964499998
  · exact win96_1928 x hlo h0 he
  · have h0q : 964500000 ≤ x := by omega
    by_cases h1 : x ≤ 964999998
    · exact win96_1929 x (by omega) h1 he
    · have h1q : 965000000 ≤ x := by omega
      by_cases h2 : x ≤ 965499998
      · exact win96_1930 x (by omega) h2 he
      · have h2q : 965500000 ≤ x := by omega
        exact win96_1931 x (by omega) hhi he
/-- LEAF: Fourth sub-block of cover_chunk96: even offsets 966000000 through
967999998 (windows 972 to 975). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block3 :
    ∀ x : ℕ, 966000000 ≤ x → x ≤ 967999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 966499998
  · exact win96_1932 x hlo h0 he
  · have h0q : 966500000 ≤ x := by omega
    by_cases h1 : x ≤ 966999998
    · exact win96_1933 x (by omega) h1 he
    · have h1q : 967000000 ≤ x := by omega
      by_cases h2 : x ≤ 967499998
      · exact win96_1934 x (by omega) h2 he
      · have h2q : 967500000 ≤ x := by omega
        exact win96_1935 x (by omega) hhi he
/-- LEAF: Fifth sub-block of cover_chunk96: even offsets 968000000 through
969999998 (windows 976 to 979). This is a finite check on 2 million range,
one quarter of the chunk, hence strictly easier than the target. -/
theorem leaf_chunk96_block4 :
    ∀ x : ℕ, 968000000 ≤ x → x ≤ 969999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 968499998
  · exact win96_1936 x hlo h0 he
  · have h0q : 968500000 ≤ x := by omega
    by_cases h1 : x ≤ 968999998
    · exact win96_1937 x (by omega) h1 he
    · have h1q : 969000000 ≤ x := by omega
      by_cases h2 : x ≤ 969499998
      · exact win96_1938 x (by omega) h2 he
      · have h2q : 969500000 ≤ x := by omega
        exact win96_1939 x (by omega) hhi he
/-- The cover_chunk96 assembly: proved from the five sub-block leaves. The
assembly does a case split on which sub-block x falls in and calls the
corresponding leaf. No sorry of its own. -/
theorem cover_chunk96_F8215 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 969999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h : x ≤ 969999998 := hhi
  have h₀ : 960000000 ≤ x := hlo
  -- Split into the five sub-blocks
  by_cases h₁ : x < 962000000
  · -- Block 0: 960000000 ≤ x < 962000000, so x ≤ 961999999
    have h₂ : x ≤ 961999998 := by
      by_contra h₃
      have h₄ : x ≥ 961999999 := by omega
      have h₅ : x < 962000000 := h₁
      omega
    exact leaf_chunk96_block0 x h₀ h₂ he
  · -- x ≥ 962000000
    by_cases h₂ : x < 964000000
    · -- Block 1: 962000000 ≤ x < 964000000, so x ≤ 963999999
      have h₃ : x ≤ 963999998 := by
        by_contra h₄
        have h₅ : x ≥ 963999999 := by omega
        have h₆ : x < 964000000 := h₂
        omega
      exact leaf_chunk96_block1 x (by omega) h₃ he
    · -- x ≥ 964000000
      by_cases h₃ : x < 966000000
      · -- Block 2: 964000000 ≤ x < 966000000, so x ≤ 965999999
        have h₄ : x ≤ 965999998 := by
          by_contra h₅
          have h₆ : x ≥ 965999999 := by omega
          have h₇ : x < 966000000 := h₃
          omega
        exact leaf_chunk96_block2 x (by omega) h₄ he
      · -- x ≥ 966000000
        by_cases h₄ : x < 968000000
        · -- Block 3: 966000000 ≤ x < 968000000, so x ≤ 967999999
          have h₅ : x ≤ 967999998 := by
            by_contra h₆
            have h₇ : x ≥ 967999999 := by omega
            have h₈ : x < 968000000 := h₄
            omega
          exact leaf_chunk96_block3 x (by omega) h₅ he
        · -- Block 4: 968000000 ≤ x ≤ 969999998
          have h₅ : 968000000 ≤ x := by omega
          have h₆ : x ≤ 969999998 := hhi
          exact leaf_chunk96_block4 x h₅ h₆ he

#print axioms leaf_chunk96_block0
#print axioms leaf_chunk96_block1
#print axioms leaf_chunk96_block2
#print axioms leaf_chunk96_block3
#print axioms leaf_chunk96_block4
#print axioms cover_chunk96_F8215

end LeanLab.DtRS1998.DecompF8215
