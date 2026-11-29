import Mathlib
import LeanLab.HelfgottMajor.PVGauss719
import LeanLab.HelfgottMajor.PVEvenPolya1122

/-! Existing sealed elementary facts moved unchanged to remove reverse imports.
AI wrote this Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor.PVEvenTrunc1122

open Real Finset

/-- Frolenkov display 13 for χ⁻¹: `|τ(χ⁻¹)| = √q` for χ primitive. PROVED. -/
theorem norm_gauss_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = sqrt q :=
  LeanLab.HelfgottMajor.PV420Split1122.norm_gauss
    (LeanLab.HelfgottMajor.PVEvenPolya1122.isPrimitive_inv hχ)

end LeanLab.HelfgottMajor.PVEvenTrunc1122

namespace LeanLab.HelfgottMajor.PVEvenTrunc1122

open Real Finset

/-- The elementary bound used in the head step, Frolenkov display 17: for 0 < y < π/2,
`0 < cot y ≤ 1/y`, from y < tan y. PROVED. -/
theorem cot_pos_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < π / 2) : 0 < cot y ∧ cot y ≤ 1 / y := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hl := lt_tan h0 h1
  have hc : cot y = 1 / tan y := by
    rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, one_div_div]
  rw [hc]
  exact ⟨one_div_pos.mpr ht, one_div_le_one_div_of_le h0 hl.le⟩

end LeanLab.HelfgottMajor.PVEvenTrunc1122

namespace LeanLab.HelfgottMajor.PVOddTrunc1122

open Real Finset

/-- Frolenkov display 14 ingredient, the elementary bound cot x < 1/x for 0 < x < π/2, at
x = π h/q with 1 ≤ h and 2h < q. PROVED. -/
theorem cot_le {q h : ℕ} (hh : 1 ≤ h) (h2 : 2 * h < q) :
    Real.cot (π * h / q) ≤ q / (π * h) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2r : (2 : ℝ) * h < q := by exact_mod_cast h2
  have hx0 : 0 < π * h / q := by positivity
  have hx1 : π * h / q < π / 2 := by
    rw [div_lt_div_iff₀ hq (by norm_num)]
    nlinarith [pi_pos]
  have ht := Real.lt_tan hx0 hx1
  have htpos : 0 < tan (π * h / q) := lt_trans hx0 ht
  have hc : Real.cot (π * h / q) = 1 / tan (π * h / q) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]
  rw [hc]
  calc 1 / tan (π * h / q) ≤ 1 / (π * h / q) := one_div_le_one_div_of_le hx0 ht.le
    _ = q / (π * h) := by rw [one_div_div]

end LeanLab.HelfgottMajor.PVOddTrunc1122

