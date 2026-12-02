import LeanLab.HelfgottMajor.SPLIT_L_one_re_ge_half_of_small_partials

/-!
A lower bound at one from the character sum of period three.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real

private theorem mod_three_partials (χ : DirichletCharacter ℂ 3) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 3)) = 0 ∨
      (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 3)) = 1 := by
  have h12 : (1 : ZMod 3) + 1 = 2 := by norm_num
  have h13 : (1 : ZMod 3) + 2 = 0 := by decide
  have he := Residue123.psum_add_period χ hχ 0
  have htwo : χ (2 : ZMod 3) = -1 := by
    have ht : (1 : ℂ) + χ (2 : ZMod 3) = 0 := by
      simpa [Finset.sum_range_succ, h12, h13, MulChar.map_zero] using he
    linear_combination ht
  rw [Residue123.sum_Icc_eq_psum, Residue123.psum_mod χ hχ]
  set k := n % 3 with hk
  have hk3 : k < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases k <;> simp [Finset.sum_range_succ, h12, htwo]

/-- LEAF. Class EASY. P0014 page 36, display 4.18. At conductor three
the Abel sum at one starts at one half and its remaining real terms
are nonnegative. -/
theorem level_three_L_one_re_ge_half (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    1 / 2 ≤ (DirichletCharacter.LFunction χ 1).re := by
  have hc := Residue123.ne_one_of_isPrimitive χ hχ (by decide)
  exact L_one_re_ge_half_of_small_partials χ hc (mod_three_partials χ hc)

end LeanLab.HelfgottMajor
