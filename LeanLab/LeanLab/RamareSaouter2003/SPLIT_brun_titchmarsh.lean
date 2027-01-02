import LeanLab.RamareSaouter2003.Decomp290a

/-!
Split of the prime-count inequality `brun_titchmarsh` in Decomp290a into a short-gap
case estimate, an integer-endpoint estimate, and a boundary-shifted gap estimate.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

/-- LEAF: small-gap case. When the gap parameter y is at most 3, the interval
contains only a few integers and the estimate follows from the elementary size
comparison for the right side. -/
theorem brun_short_gap (x y : ℝ) (hx : 0 < x) (hy : 1 < y) (hy3 : y ≤ 3) :
    ((((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℕ) : ℝ) <
      2 * y / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlogpos : 0 < Real.log y := Real.log_pos hy
  have hsmall : (3 : ℝ) * Real.log y < 2 * y := by
    by_cases hy' : y = 3
    · subst y
      have hlog3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      nlinarith
    · have hylt : y < 3 := lt_of_le_of_ne hy3 hy'
      have hle : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
      nlinarith
  have h3lt : (3 : ℝ) < 2 * y / Real.log y := by
    rw [lt_div_iff₀ hlogpos]
    nlinarith
  set a := ⌊x⌋₊
  set b := ⌊x + y⌋₊
  have hxnonneg : (0 : ℝ) ≤ x := le_of_lt hx
  have hxlt : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxynonneg : (0 : ℝ) ≤ x + y := by linarith
  have hb_lt : b < a + 4 := by
    rw [Nat.floor_lt hxynonneg]
    push_cast
    nlinarith
  have hba : b - a ≤ 3 := by omega
  have hcard : (((Finset.Ioc a b).filter Nat.Prime).card : ℕ) ≤ 3 := by
    calc (((Finset.Ioc a b).filter Nat.Prime).card : ℕ)
        ≤ (Finset.Ioc a b).card := Finset.card_filter_le _ _
      _ = b - a := Nat.card_Ioc a b
      _ ≤ 3 := hba
  have hcardr : ((((Finset.Ioc a b).filter Nat.Prime).card : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast hcard
  exact lt_of_le_of_lt hcardr h3lt

/-- LEAF: integer-endpoint estimate. For natural endpoints m and n whose
distance is at least 2, the number of primes in the interval (m, n] is less
than twice the length divided by the logarithm of the length. -/
theorem brun_integer_gap (m n : ℕ) (hmn : 2 ≤ n - m) :
    ((((Finset.Ioc m n).filter Nat.Prime).card : ℕ) : ℝ) <
      2 * ((n - m : ℕ) : ℝ) / Real.log ((n - m : ℕ) : ℝ) := by
  sorry

/-- LEAF: boundary-shifted gap case. When y is greater than 3 and the integer
length of the interval exceeds y, the number of primes in the interval is less
than twice y divided by the logarithm of y. -/
theorem brun_shift_gap (x y : ℝ) (hx : 0 < x) (hy : 3 < y)
    (hgt : y < ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ)) :
    ((((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℕ) : ℝ) <
      2 * y / Real.log y := by
  sorry

/-- For positive a and b with 3 ≤ a ≤ b, the function t divided by log t is
increasing. This elementary comparison bridges the integer-endpoint bound and
the real-gap bound. -/
private lemma div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 1 < Real.log a := by
    have he : Real.exp 1 < 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    exact (Real.lt_log_iff_exp_lt ha0).mpr (lt_of_lt_of_le he ha)
  have hlogapos : 0 < Real.log a := by linarith
  have hlogbpos : 0 < Real.log b := by
    exact lt_of_lt_of_le hlogapos (Real.log_le_log ha0 hab)
  rw [div_le_div_iff₀ hlogapos hlogbpos]
  have h1 : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hlogdiv : Real.log (b / a) = Real.log b - Real.log a :=
    Real.log_div hb0.ne' ha0.ne'
  have h1' : Real.log b - Real.log a ≤ b / a - 1 := by
    rwa [hlogdiv] at h1
  have hmul := mul_le_mul_of_nonneg_left h1' ha0.le
  have hsimp : a * (b / a - 1) = b - a := by
    field_simp [ha0.ne']
  have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
    rwa [hsimp] at hmul
  have h4 : b - a ≤ (b - a) * Real.log a := by
    have hba : 0 ≤ b - a := by linarith
    have := mul_le_mul_of_nonneg_left hla.le hba
    simpa using this
  nlinarith [h2, h4]

/-- The target inequality assembled from the short-gap estimate, the
integer-endpoint estimate, and the boundary-shifted gap estimate. -/
theorem brun_titchmarsh_split : MVBrunTitchmarsh := by
  intro x y hx hy
  by_cases hy3 : y ≤ 3
  · exact brun_short_gap x y hx hy hy3
  · have hy3' : 3 < y := lt_of_not_ge hy3
    have hx0 : 0 ≤ x := le_of_lt hx
    have hy0 : 0 ≤ y := by linarith
    have hfloor_bound : ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x + y⌋₊ := by
      apply Nat.le_floor
      push_cast
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have hyle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      linarith
    have hyfloor : 3 ≤ ⌊y⌋₊ := by
      apply Nat.le_floor
      exact le_of_lt hy3'
    have hsub : 3 ≤ ⌊x + y⌋₊ - ⌊x⌋₊ := by omega
    by_cases hle : ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ y
    · have h1 := brun_integer_gap ⌊x⌋₊ ⌊x + y⌋₊ (by omega)
      have ha3 : (3 : ℝ) ≤ ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hsub
      have hmono := div_log_mono ha3 hle
      have h2 : 2 * ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) /
            Real.log ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * y / Real.log y := by
        calc
          2 * ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) /
                Real.log ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ)
              = 2 * (((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) /
                  Real.log ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ)) := by ring
          _ ≤ 2 * (y / Real.log y) := by gcongr
          _ = 2 * y / Real.log y := by ring
      exact lt_of_lt_of_le h1 h2
    · have hgt : y < ((⌊x + y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := lt_of_not_ge hle
      exact brun_shift_gap x y hx hy3' hgt

end LeanLab.RamareSaouter2003.Decomp290a
