/-
Split of the fixed exponent exceptional set power bound into a large-X
asymptotic estimate with a threshold and a finite-range small-X estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: the large-X estimate step, giving a constant and a threshold above
which the exceptional count is bounded by that constant times X to the power
1 - 0.079. -/
theorem leaf_li1999_large_x_estimate :
    ∃ C : ℝ, ∃ X0 : ℕ,
      ∀ X : ℕ, X0 ≤ X →
        (LeanLab.ExceptionalSet.E X : ℝ) ≤ C * (X : ℝ) ^ (1 - 0.079 : ℝ) := by
  sorry

/-- LEAF: the small-X finite-range step, bounding the exceptional count for
positive X up to a finite threshold N by N times X to the power 1 - 0.079. -/
theorem leaf_li1999_small_x_estimate :
    ∀ N X : ℕ, 1 ≤ X → X ≤ N →
      (LeanLab.ExceptionalSet.E X : ℝ) ≤
        (N : ℝ) * (X : ℝ) ^ (1 - 0.079 : ℝ) := by
  intro N X hX hXN
  have hXpow : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 0.079 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  calc
    (LeanLab.ExceptionalSet.E X : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr ((LeanLab.ExceptionalSet.E_le X).trans hXN)
    _ ≤ (N : ℝ) * (X : ℝ) ^ (1 - 0.079 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg N) hXpow

/-- Assembly of the fixed exponent power bound from the large-X asymptotic
estimate and the small-X finite-range estimate. -/
theorem li1999_split : Li1999 := by
  unfold Li1999 LeanLab.ExceptionalSet.PowerBound
  obtain ⟨C, X0, hLarge⟩ := leaf_li1999_large_x_estimate
  refine ⟨max C (max (X0 : ℝ) 0), ?_⟩
  intro X hX
  have hXnonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hpow_nonneg : (0 : ℝ) ≤ (X : ℝ) ^ (1 - 0.079 : ℝ) :=
    Real.rpow_nonneg hXnonneg _
  by_cases hle : X0 ≤ X
  · have hb := hLarge X hle
    have hC : C ≤ max C (max (X0 : ℝ) 0) := le_max_left _ _
    exact le_trans hb (mul_le_mul_of_nonneg_right hC hpow_nonneg)
  · have hlt : X < X0 := Nat.lt_of_not_ge hle
    have hb := leaf_li1999_small_x_estimate X0 X hX (le_of_lt hlt)
    have hX0le : (X0 : ℝ) ≤ max C (max (X0 : ℝ) 0) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans hb (mul_le_mul_of_nonneg_right hX0le hpow_nonneg)

end LeanLab.Languasco2004.EncA
