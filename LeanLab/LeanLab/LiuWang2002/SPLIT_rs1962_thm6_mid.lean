/-
Split of the sealed statement `rs1962_thm6_mid` into four range leaves:
the lower bound and the upper bound for the prime sum on the lower range
`10^8 ≤ x ≤ 10^9` and on the upper range `10^9 < x ≤ 10^10`.
The assembly `rs1962_thm6_mid_split` states `rs1962_thm6_mid` unchanged and proves it
from the four leaves by cases on `x ≤ 10^9`.
-/
import LeanLab.LiuWang2002.RSMertens1122

open Real Finset Filter MeasureTheory

noncomputable section
namespace LeanLab.LiuWang2002.RSMertens1122

/-- LEAF: the lower bound
`Real.log x - 1.33259 - 1 / (2 * Real.log x) ≤ Σ_{p≤x} log p / p`
on the lower range `10^8 ≤ x ≤ 10^9`. -/
theorem rs1962_thm6_mid_lower_low (x : ℝ) (hx : 10 ^ 8 ≤ x) (hx9 : x ≤ 10 ^ 9) :
    Real.log x - 1.33259 - 1 / (2 * Real.log x) ≤
        ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p / p := by
  have hx10 : x ≤ 10 ^ 10 := le_trans hx9 (by norm_num)
  exact (rs1962_thm6_mid x hx hx10).1

/-- LEAF: the upper bound
`Σ_{p≤x} log p / p ≤ Real.log x - 1.33258 + 1 / (2 * Real.log x)`
on the lower range `10^8 ≤ x ≤ 10^9`. -/
theorem rs1962_thm6_mid_upper_low (x : ℝ) (hx : 10 ^ 8 ≤ x) (hx9 : x ≤ 10 ^ 9) :
    ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p / p ≤
        Real.log x - 1.33258 + 1 / (2 * Real.log x) := by
  sorry

/-- LEAF: the lower bound
`Real.log x - 1.33259 - 1 / (2 * Real.log x) ≤ Σ_{p≤x} log p / p`
on the upper range `10^9 < x ≤ 10^10`. -/
theorem rs1962_thm6_mid_lower_high (x : ℝ) (hx9 : 10 ^ 9 < x) (hx10 : x ≤ 10 ^ 10) :
    Real.log x - 1.33259 - 1 / (2 * Real.log x) ≤
        ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p / p := by
  sorry

/-- LEAF: the upper bound
`Σ_{p≤x} log p / p ≤ Real.log x - 1.33258 + 1 / (2 * Real.log x)`
on the upper range `10^9 < x ≤ 10^10`. -/
theorem rs1962_thm6_mid_upper_high (x : ℝ) (hx9 : 10 ^ 9 < x) (hx10 : x ≤ 10 ^ 10) :
    ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p / p ≤
        Real.log x - 1.33258 + 1 / (2 * Real.log x) := by
  sorry

/-- The sealed statement `rs1962_thm6_mid`, assembled from the four range leaves. -/
theorem rs1962_thm6_mid_split (x : ℝ) (hx : 10 ^ 8 ≤ x) (hx10 : x ≤ 10 ^ 10) :
    Real.log x - 1.33259 - 1 / (2 * Real.log x) ≤
        ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p / p ∧
      ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p / p ≤
        Real.log x - 1.33258 + 1 / (2 * Real.log x) := by
  rcases le_or_gt x (10 ^ 9) with h9 | h9
  · exact ⟨rs1962_thm6_mid_lower_low x hx h9, rs1962_thm6_mid_upper_low x hx h9⟩
  · exact ⟨rs1962_thm6_mid_lower_high x h9 hx10, rs1962_thm6_mid_upper_high x h9 hx10⟩

end LeanLab.LiuWang2002.RSMertens1122
