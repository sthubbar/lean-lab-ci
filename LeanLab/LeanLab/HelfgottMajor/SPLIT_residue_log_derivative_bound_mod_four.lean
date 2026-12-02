import LeanLab.HelfgottMajor.SPLIT_L_one_re_ge_half_of_small_partials
import LeanLab.HelfgottMajor.SPLIT_residue_bound_of_value_and_strip_norm

/-!
The residue estimate at conductor four from the direct Abel lower bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

private theorem mod_four_partials (χ : DirichletCharacter ℂ 4) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 4)) = 0 ∨
      (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 4)) = 1 := by
  have h12 : (1 : ZMod 4) + 1 = 2 := by norm_num
  have h13 : (1 : ZMod 4) + 2 = 3 := by norm_num
  have h14 : (1 : ZMod 4) + 3 = 0 := by decide
  have htwo : χ (2 : ZMod 4) = 0 := by
    apply χ.map_nonunit
    change ¬ IsUnit ((2 : ℕ) : ZMod 4)
    rw [ZMod.isUnit_iff_coprime 2 4]
    decide
  have hzero : χ (0 : ZMod 4) = 0 := by
    apply χ.map_nonunit
    change ¬ IsUnit ((0 : ℕ) : ZMod 4)
    rw [ZMod.isUnit_iff_coprime 0 4]
    decide
  have hthree : χ (3 : ZMod 4) = -1 := by
    have hsum := Residue123.psum_add_period χ hχ 0
    have hthree' : (1 : ℂ) + χ (3 : ZMod 4) = 0 := by
      simpa [Finset.sum_range_succ, h12, h13, h14, htwo, hzero] using hsum
    linear_combination hthree'
  rw [Residue123.sum_Icc_eq_psum, Residue123.psum_mod χ hχ]
  set k := n % 4
  have hk : k < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases k <;> simp [Finset.sum_range_succ, h12, h13, htwo, hthree]

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.18, 4.19 and 4.23.
At conductor four the initial sums are zero or one. The direct Abel
lower bound and Cauchy estimate give the sealed residue constant. -/
theorem residue_log_derivative_bound_mod_four (χ : DirichletCharacter ℂ 4)
    (hχ : χ.IsPrimitive) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ (by decide)) := by
  have hq : (4 : ℕ) ≠ 1 := by decide
  have hχ' := Residue123.ne_one_of_isPrimitive χ hχ hq
  have hp := mod_four_partials χ hχ'
  have hM : (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 4)‖) ≤ 1 := by
    apply ciSup_le
    intro n
    rcases hp n with h | h <;> simp [h]
  exact residue_bound_of_value_and_strip_norm χ hχ hq (hM.trans (by norm_num))
    (L_one_re_ge_half_of_small_partials χ hχ' hp)

end LeanLab.HelfgottMajor
