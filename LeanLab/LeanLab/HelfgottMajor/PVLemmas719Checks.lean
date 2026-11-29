import LeanLab.HelfgottMajor.PolyaVinogradov123
import LeanLab.HelfgottMajor.PV420Split1122
import LeanLab.HelfgottMajor.PVCases1122
import LeanLab.HelfgottMajor.PVLemmas1122
import LeanLab.HelfgottMajor.PVAbsSinFourier1122
import LeanLab.HelfgottMajor.PVCosLower1122
import LeanLab.HelfgottMajor.PVSec4Core1122
import LeanLab.HelfgottMajor.PVEvenTrunc1122
import LeanLab.HelfgottMajor.PVOddTrunc1122
import LeanLab.HelfgottMajor.PVCotTail1122
import LeanLab.HelfgottMajor.PVOddLarge1122

/-!
Preserved type comparisons after removing reverse imports in the Pomerance proof chain.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PVAbsSinFourier1122

/-- The type of the proved theorem is exactly that of the LEAF in `PVLemmas1122`. -/
example : type_of% @abs_sin_fourier =
    type_of% @LeanLab.HelfgottMajor.PVLemmas1122.abs_sin_fourier := rfl

end LeanLab.HelfgottMajor.PVAbsSinFourier1122

namespace LeanLab.HelfgottMajor.PVCosLower1122

example : type_of% @cos_partial_lower = type_of% @PVLemmas1122.cos_partial_lower := rfl

end LeanLab.HelfgottMajor.PVCosLower1122

namespace LeanLab.HelfgottMajor.PVSec4Core1122

example : type_of% @sec4_core = type_of% @LeanLab.HelfgottMajor.PVLemmas1122.sec4_core := rfl

end LeanLab.HelfgottMajor.PVSec4Core1122

namespace LeanLab.HelfgottMajor.PVLemmas1122

example : type_of% @pomerance_lemma3 =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_lemma3 := rfl

end LeanLab.HelfgottMajor.PVLemmas1122

namespace LeanLab.HelfgottMajor.PVLemmas1122

example : type_of% @pomerance_sec4 =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_sec4 := rfl

end LeanLab.HelfgottMajor.PVLemmas1122

open Real Finset in
example : (∑ j ∈ Icc 1 (1 : ℕ), |sin (j * (0 : ℝ))| / j) <
    2 / π * log 1 + 2 / π * (eulerMascheroniConstant + log 2 + 3 / 1) := by
  simpa using LeanLab.HelfgottMajor.PVLemmas1122.pomerance_lemma3 0 1 (by norm_num)

open Real Finset in
example : (∑ m ∈ Icc 1 (1 : ℕ), |cos (m * (0 : ℝ)) - cos (m * (0 : ℝ))| / m) <
    log 1 + eulerMascheroniConstant + log 2 + 3 / 1 := by
  simpa using LeanLab.HelfgottMajor.PVLemmas1122.pomerance_sec4 0 0 1 (by norm_num)

namespace LeanLab.HelfgottMajor.PV420Split1122

example : type_of% @polya_vinogradov_4_20 =
    type_of% @LeanLab.HelfgottMajor.PolyaVinogradov123.polya_vinogradov_4_20 := rfl

end LeanLab.HelfgottMajor.PV420Split1122

namespace LeanLab.HelfgottMajor.PVCotTail1122

example : type_of% @cot_tail = type_of% @LeanLab.HelfgottMajor.PVEvenTrunc1122.cot_tail := rfl

end LeanLab.HelfgottMajor.PVCotTail1122

namespace LeanLab.HelfgottMajor.PVOddLarge1122

example : type_of% @odd_truncated_large =
    type_of% @LeanLab.HelfgottMajor.PVOddTrunc1122.odd_truncated_large := rfl

end LeanLab.HelfgottMajor.PVOddLarge1122

namespace LeanLab.HelfgottMajor.PVEvenTrunc1122

example : type_of% @even_truncated =
    type_of% @LeanLab.HelfgottMajor.PVCases1122.even_truncated := rfl

end LeanLab.HelfgottMajor.PVEvenTrunc1122

namespace LeanLab.HelfgottMajor.PVOddTrunc1122

example : type_of% @odd_truncated =
    type_of% @LeanLab.HelfgottMajor.PVCases1122.odd_truncated := rfl

end LeanLab.HelfgottMajor.PVOddTrunc1122

namespace LeanLab.HelfgottMajor.PVCases1122

example : type_of% @pomerance_even_case =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_even_case := rfl

end LeanLab.HelfgottMajor.PVCases1122

namespace LeanLab.HelfgottMajor.PVCases1122

example : type_of% @pomerance_odd_case =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_odd_case := rfl

end LeanLab.HelfgottMajor.PVCases1122

/-- Concrete primitive quadratic instance for the even Pomerance branch. -/
example : ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ χ (-1) = 1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by simp [ZMod.ringChar_zmod_n]
  let χ : DirichletCharacter ℂ 5 :=
    (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).2
    exact quadraticChar_ne_one hchar
  have hp : χ.IsPrimitive := by
    change χ.conductor = 5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp χ.conductor_dvd_level with h | h
    · exact (hne ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).2 h)).elim
    · exact h
  refine ⟨χ, hp, ?_⟩
  have hv : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_neg_one hchar]
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  simpa only [χ, MulChar.ringHomComp_apply, hv, map_one, map_neg] using
    (show (Int.castRingHom ℂ) (1 : ℤ) = (1 : ℂ) by simp)

/-- Concrete primitive quadratic instance for the odd Pomerance branch. -/
example : ∃ χ : DirichletCharacter ℂ 7, χ.IsPrimitive ∧ χ (-1) = -1 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) ≠ 2 := by simp [ZMod.ringChar_zmod_n]
  let χ : DirichletCharacter ℂ 7 :=
    (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).2
    exact quadraticChar_ne_one hchar
  have hp : χ.IsPrimitive := by
    change χ.conductor = 7
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp χ.conductor_dvd_level with h | h
    · exact (hne ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).2 h)).elim
    · exact h
  refine ⟨χ, hp, ?_⟩
  have hv : quadraticChar (ZMod 7) (-1) = -1 := by
    rw [quadraticChar_neg_one hchar]
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  simpa only [χ, MulChar.ringHomComp_apply, hv, map_one, map_neg] using
    (show (Int.castRingHom ℂ) (-1 : ℤ) = (-1 : ℂ) by simp)
