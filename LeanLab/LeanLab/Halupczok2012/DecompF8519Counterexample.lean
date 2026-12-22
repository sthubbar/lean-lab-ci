import LeanLab.Halupczok2012.DecompF8519

/-!
The per-modulus estimate in PPS1984 page 531 display 4 is used with a
window no longer than the scale. A concrete input refutes the sealed
auxiliary statement that omits this condition.
https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0/
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8519

open Finset Feed1122LargeModuliS136Char
open scoped Classical

/-- The sealed one-modulus leaf without the upper bound on the window length
is false at scale 1 divided by 100 and window length 1 divided by 2. -/
theorem not_primBound_le_const_mul_x : ¬ (type_of% LEAF_primBound_le_const_mul_x) := by
  intro hbound
  let x : ℝ := 1 / 100
  let y : ℝ := 1 / 2
  have hxp : 0 < x := by norm_num [x]
  have hyp : 0 < y := by norm_num [y]
  have hq : (1 : ℕ) ∈ Icc 1 ⌊y * x ^ (-(1 / 2 : ℝ))⌋₊ := by
    apply mem_Icc.mpr
    refine ⟨le_rfl, Nat.le_floor ?_⟩
    have hsqrt : Real.sqrt x = 1 / 10 := by
      rw [Real.sqrt_eq_iff_eq_sq hxp.le (by norm_num)]
      norm_num [x]
    rw [Real.rpow_neg hxp.le, ← Real.sqrt_eq_rpow, hsqrt]
    norm_num [y]
  have h := hbound x y hxp hyp.le (fun _ => y) (fun _ => x)
    (fun _ => ⟨hyp, le_rfl⟩) (fun _ => ⟨by linarith, le_rfl⟩) 1 hq
  change primBound x y 1 ≤ (3 * (Real.log 4 + 4) + 1) * x at h
  have hx0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num [x])
  have hxy0 : ⌊x + y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num [x, y])
  let χ : DirichletCharacter ℂ 1 := 1
  have hχ : ‖charE x y χ.primitiveCharacter‖ = y := by
    dsimp only [χ]
    rw [DirichletCharacter.primitiveCharacter_one, charE, ite_eq_left rfl, psiChi, psiChi, hxy0, hx0]
    simp only [Ioc_self, sum_empty, sub_self, zero_sub, norm_neg, Complex.norm_real]
    exact abs_of_pos hyp
  have hb : y ≤ primBound x y 1 := by
    unfold primBound
    rw [dite_eq_right (by decide), Nat.totient_one, Nat.cast_one, div_one, one_mul]
    calc
      _ = ‖charE x y χ.primitiveCharacter‖ := hχ.symm
      _ ≤ _ := single_le_sum
        (f := fun ξ : DirichletCharacter ℂ 1 => ‖charE x y ξ.primitiveCharacter‖)
        (fun _ _ => norm_nonneg _) (mem_univ χ)
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  norm_num [x, y] at h hb
  linarith only [h, hb, hlog]

end LeanLab.Halupczok2012.DecompF8519
