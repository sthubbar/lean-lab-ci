import LeanLab.ExceptionalSet.KnapowskiSplit1129
import LeanLab.ExceptionalSet.KnapowskiSec7Small1129
import LeanLab.ExceptionalSet.SPLIT_KnapowskiSections78_1129_814

/-!
Split of the sections 7 and 8 step for Knapowski 1962.

The target follows from three estimates. First, a reciprocal sum over the
prime powers in the selected interval has an absolute bound. Second, the part
supported on the primes dividing the modulus has a small bound. Third, the sum
over the prime powers with character value one turns the exponential lower
bound into a lower bound for the zero gap.

The three leaves are the individual estimates. The assembly uses the proved
section 7 reduction and combines the estimates. It has no admission of its
own.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.DecompF10112

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

/-- LEAF: Step one bounds the reciprocal sum over all selected prime powers
by a constant depending only on the endpoints of the interval. -/
theorem leaf_F10112_reciprocal_bound :
    type_of% @leaf_knapowski_c35_1129 :=
  KnapowskiSec7Small1129.knapowski_c35_1129

/-- LEAF: Step two bounds the reciprocal sum over the selected prime powers
supported on the primes dividing the modulus by a negative power of the scale. -/
theorem leaf_F10112_ramified_bound :
    type_of% @leaf_knapowski_ramified_1129 :=
  KnapowskiSec7Small1129.knapowski_ramified1129

/-- LEAF: Step three converts the positive prime power estimate into the
lower bound for the zero gap. -/
theorem leaf_F10112_positive_to_gap :
    type_of% @leaf_knapowski_display72_to_21_1129 :=
  SplitKnapowskiSections78_1129_814.leaf_knapowski_display72_to_21_proved_task814

/-- Assembly of the split. The reciprocal bound and the ramified bound give
the positive prime power alternative. The positive prime power estimate then
gives the required zero gap bound. -/
theorem leaf_knapowski_sections7to8_1129_F10112 : ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  have h72 : Display72_1129 :=
    display72_of_pieces1129 leaf_F10112_reciprocal_bound leaf_F10112_ramified_bound
  exact knapowski_sections7to8_of_pieces1129
    leaf_F10112_reciprocal_bound leaf_F10112_ramified_bound leaf_F10112_positive_to_gap

end LeanLab.ExceptionalSet.UpJ200.DecompF10112

#print axioms LeanLab.ExceptionalSet.UpJ200.DecompF10112.leaf_knapowski_sections7to8_1129_F10112
#print axioms LeanLab.ExceptionalSet.UpJ200.DecompF10112.leaf_F10112_reciprocal_bound
#print axioms LeanLab.ExceptionalSet.UpJ200.DecompF10112.leaf_F10112_ramified_bound
#print axioms LeanLab.ExceptionalSet.UpJ200.DecompF10112.leaf_F10112_positive_to_gap
