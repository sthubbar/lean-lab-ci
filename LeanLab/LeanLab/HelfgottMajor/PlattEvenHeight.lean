import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LeanLab.HelfgottMajor

/-- The two branches of Platt's even modulus height in Helfgott Section 4.6
page 56 meet at modulus 125000. This is the arithmetic of the displayed maximum.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem platt_even_height_eq_piecewise (q : ℕ) (hq : 0 < q) :
    max (100000000 / (q : ℝ)) (200 + 75000000 / (q : ℝ)) =
      if q ≤ 125000 then 100000000 / (q : ℝ) else 200 + 75000000 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hprod : (200 + 75000000 / (q : ℝ)) * q = 200 * q + 75000000 := by
    rw [add_mul, div_mul_cancel₀ _ hqR.ne']
  by_cases h : q ≤ 125000
  · rw [ite_eq_left h]
    apply max_eq_left
    rw [le_div_iff₀ hqR, hprod]
    have hR : (q : ℝ) ≤ 125000 := by exact_mod_cast h
    linarith only [hR]
  · rw [ite_eq_right h]
    apply max_eq_right
    rw [div_le_iff₀ hqR, hprod]
    have hR : (125000 : ℝ) < q := by exact_mod_cast (lt_of_not_ge h)
    linarith only [hR]

end LeanLab.HelfgottMajor
