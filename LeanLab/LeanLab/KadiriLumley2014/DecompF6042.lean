/-
SPLIT of verified_height_three_e12_S10 from SPLIT_endpoint_mid_height_zero_sum_high.lean.
The zeros with ordinate at most 3e12 lie on the critical line by the verification of
Platt and Trudgian 2021, Theorem 2.4 a. This splits the equality into two inequalities.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_mid_height_zero_sum_high

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open scoped ComplexConjugate
open Task64

/-- LEAF: Every nontrivial zero with absolute ordinate at most 3e12 has real part at most 1/2.
This is the upper bound half of the Platt-Trudgian 2021 verification. Class HARD. -/
theorem LEAF_real_part_le_half
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hγ : |ρ.1.im| ≤ 3000000000000) : (ρ : ℂ).re ≤ 1 / 2 := by
  exact le_of_eq (verified_height_three_e12_S10 ρ hγ)

/-- LEAF: Every nontrivial zero with absolute ordinate at most 3e12 has real part at least 1/2.
This is the lower bound half of the Platt-Trudgian 2021 verification. Class HARD. -/
theorem LEAF_real_part_ge_half
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hγ : |ρ.1.im| ≤ 3000000000000) : (ρ : ℂ).re ≥ 1 / 2 := by
  exact ge_of_eq (verified_height_three_e12_S10 ρ hγ)

/-- Assembly: every nontrivial zero with absolute ordinate at most 3e12 has real part exactly 1/2,
proved from the two inequality leaves. -/
theorem verified_height_three_e12_S10_F6042
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hγ : |ρ.1.im| ≤ 3000000000000) : (ρ : ℂ).re = 1 / 2 := by
  have h₁ := LEAF_real_part_le_half ρ hγ
  have h₂ := LEAF_real_part_ge_half ρ hγ
  have h₃ : (ρ : ℂ).re = 1 / 2 := by
    have h₄ : (ρ : ℂ).re ≤ 1 / 2 := h₁
    have h₅ : (ρ : ℂ).re ≥ 1 / 2 := h₂
    linarith
  exact h₃

end LeanLab.KadiriLumley2014.Task92
