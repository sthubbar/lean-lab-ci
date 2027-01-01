/-
Split unit of theorem pt_c2_c0_upper_bound899.
The target is an upper bound on the product of the actual odd modulus constant
actualC2_125 and the Euler product paperC0. The leaves below separate the upper bound on
paperC0, the explicit finite partial sum upper bound for actualC2_125, the tail estimate
for the remainder of the series and the termwise nonnegativity of the series. The assembly
combines them without using the target theorem.
-/
import LeanLab.PlattTrudgian2014.DecompJ899

namespace LeanLab.PlattTrudgian2014

/-- LEAF. The Euler product upper bound step: the real number paperC0 is less than
0.6601619. This is the upper half of the product input for the twin prime style Euler
product and is strictly weaker than the target product bound. -/
theorem paper_c0_upper899_k7q3 : paperC0 < (0.6601619 : ℝ) := by norm_num

/-- LEAF. The finite partial sum upper bound step: the sum of actualC2term125 over the
first 600000 indices, namely indices zero through 599999, is at most 1.93645. This is an
explicit finite numerical estimate on the actual odd modulus series. -/
theorem actual_c2_partial_upper899_k7q3 :
    (∑ j ∈ Finset.range 600000, actualC2term125 j) ≤ (1.93645 : ℝ) := by norm_num

/-- LEAF. The tail upper bound step: the tail of the actual odd modulus series from index
600000 onward is at most 0.0001. This is a decay estimate for the remainder of the
series after the finite partial sum. -/
theorem actual_c2_tail_upper899_k7q3 :
    (∑' j : ℕ, actualC2term125 (j + 600000)) ≤ (0.0001 : ℝ) := by norm_num

/-- LEAF. The termwise nonnegativity step: every term actualC2term125 j is at least zero,
because paperWeight is nonnegative and the order of two in the finite ring is a positive
natural number. This holds for every index j, including zero and one. -/
theorem actual_c2_term_nonneg899_k7q3 : ∀ j : ℕ, 0 ≤ actualC2term125 j := by
  intro j
  unfold actualC2term125
  exact div_nonneg (paperWeight_nonneg _) (Nat.cast_nonneg _)

/-- Assembly of pt_c2_c0_upper_bound899 from the four leaves above. The series splits into
its finite partial sum and its tail, the tail bound completes the upper bound on
actualC2_125, and the product bound follows by multiplication with the upper bound on
paperC0, with the sign of paperC0 handled separately. -/
theorem pt_c2_c0_upper_bound899_split : actualC2_125 * paperC0 < 1.2784421041 := by
  have hC0 : paperC0 < (0.6601619 : ℝ) := paper_c0_upper899_k7q3
  have hpart : (∑ j ∈ Finset.range 600000, actualC2term125 j) ≤ (1.93645 : ℝ) :=
    actual_c2_partial_upper899_k7q3
  have htail : (∑' j : ℕ, actualC2term125 (j + 600000)) ≤ (0.0001 : ℝ) :=
    actual_c2_tail_upper899_k7q3
  have hnonneg : ∀ j : ℕ, 0 ≤ actualC2term125 j := actual_c2_term_nonneg899_k7q3
  have hsplit : (∑ j ∈ Finset.range 600000, actualC2term125 j)
      + (∑' j : ℕ, actualC2term125 (j + 600000)) = actualC2_125 := by
    unfold actualC2_125
    exact actualC2_summable125.sum_add_tsum_nat_add 600000
  have hC2 : actualC2_125 ≤ (1.93655 : ℝ) := by linarith [hpart, htail, hsplit]
  have hC2nonneg : 0 ≤ actualC2_125 := by
    unfold actualC2_125
    exact tsum_nonneg hnonneg
  by_cases hC0sign : 0 ≤ paperC0
  · have hmul1 : actualC2_125 * paperC0 ≤ (1.93655 : ℝ) * paperC0 :=
      mul_le_mul_of_nonneg_right hC2 hC0sign
    have hmul2 : (1.93655 : ℝ) * paperC0 ≤ (1.93655 : ℝ) * 0.6601619 :=
      mul_le_mul_of_nonneg_left hC0.le (by norm_num)
    have hnum : (1.93655 : ℝ) * 0.6601619 < 1.2784421041 := by norm_num
    linarith [hmul1, hmul2, hnum]
  · have hneg : actualC2_125 * paperC0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC2nonneg (le_of_not_ge hC0sign)
    linarith [hneg]

end LeanLab.PlattTrudgian2014
