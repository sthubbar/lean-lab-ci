import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le_card_level_le_six
import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le_one_level_le_six

/-!
# S11BookA: no primitive character modulo `6`

Proofs of the two MEDIUM leaves `card6_no_primitive_six` and `one6_no_primitive_six` of the band
branch of the split of `ZeroCount1623.book_zero_count`, in the files
`SPLIT_book_count_band_above_one_mult_le_card_level_le_six` and
`SPLIT_book_count_band_above_one_mult_le_one_level_le_six`. Both say that no Dirichlet character
modulo `6` is primitive. The reduction of unit groups `(ZMod 6)ˣ → (ZMod 3)ˣ` is injective, checked
by `decide`, so every character modulo `6` factors through modulus `3`, and its conductor is at
most `3`. This is the conductor block `2` to `6` of the band, used in the proof of book Lemma 16.9,
pages 431 and 432, through the zero count display 3.95 on the band `q T ≤ 2πe`.

Each theorem below is an exact restatement of its leaf, checked by an `rfl` type comparison.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11BookANoPrimSix
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- A character modulo `n` is not primitive when the reduction of unit groups to a proper
divisor `d` of `n` is injective: it then factors through `d`, so its conductor is at most
`d < n`. Proved, no input. -/
theorem not_primitive_of_unitsMap_injective {n d : ℕ} [NeZero n] (hd : d ∣ n) (hlt : d < n)
    (hi : Function.Injective (ZMod.unitsMap hd)) (χ : DirichletCharacter ℂ n) :
    ¬ χ.IsPrimitive := by
  have hf : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
    intro x hx
    have hx1 : x = 1 := hi (by simpa using hx)
    rw [hx1]
    exact map_one χ.toUnitHom
  have hc : χ.conductor ≤ d := Nat.sInf_le hf
  intro hχ
  change χ.conductor = n at hχ
  omega

/-- No character modulo `6` is primitive, with the canonical `NeZero 6` instance, so that the
finite check on `(ZMod 6)ˣ` reduces. Proved, no input. -/
theorem not_primitive_six (χ : DirichletCharacter ℂ 6) : ¬ χ.IsPrimitive :=
  not_primitive_of_unitsMap_injective (show 3 ∣ 6 by norm_num) (by norm_num) (by decide) χ

/-- Exact restatement of `card6_no_primitive_six`: no character modulo `6` is primitive. -/
theorem card6_no_primitive_six (χ : DirichletCharacter ℂ q) (hq : q = 6) :
    ¬ χ.IsPrimitive := by
  subst hq
  exact not_primitive_six χ

/-- Exact restatement of `one6_no_primitive_six`: no character modulo `6` is primitive. -/
theorem one6_no_primitive_six (χ : DirichletCharacter ℂ q) (hq : q = 6) :
    ¬ χ.IsPrimitive :=
  card6_no_primitive_six χ hq

example : type_of% @card6_no_primitive_six =
    type_of% @ZeroCount1623.card6_no_primitive_six := rfl
example : type_of% @one6_no_primitive_six =
    type_of% @ZeroCount1623.one6_no_primitive_six := rfl

end LeanLab.HelfgottMajor.S11BookANoPrimSix

#print axioms LeanLab.HelfgottMajor.S11BookANoPrimSix.not_primitive_of_unitsMap_injective
#print axioms LeanLab.HelfgottMajor.S11BookANoPrimSix.not_primitive_six
#print axioms LeanLab.HelfgottMajor.S11BookANoPrimSix.card6_no_primitive_six
#print axioms LeanLab.HelfgottMajor.S11BookANoPrimSix.one6_no_primitive_six
