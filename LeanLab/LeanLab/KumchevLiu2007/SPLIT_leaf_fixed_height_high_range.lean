import LeanLab.KumchevLiu2007.SPLIT_leaf_fixed_height_centered_prefix

/-!
Leaf split for `leaf_fixed_height_high_range`. The upper range estimate is
reduced to the difference form of the explicit formula taken between the base
point `T` and the endpoint `x`, together with zero set uniqueness, floor
monotonicity, and the two finite sum difference identities.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open LeanLab.PerelliPintz1992.Section6 (zeroTruncation mem_zeroTruncation)
open scoped Classical

/-- LEAF. This is the zero set uniqueness step: two finite sets satisfying the
same zero set predicate for one character and height are equal. -/
theorem leaf_high_range_zero_set_unique {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {T : ℝ} {Z Z' : Finset ℂ}
    (hZ : IsZeroSet χ T Z) (hZ' : IsZeroSet χ T Z') : Z = Z' := by
  ext ρ
  rw [hZ ρ, hZ' ρ]

/-- LEAF. This is the floor monotonicity step: for `T ≤ x` the integer
cutoff at `T` is at most the integer cutoff at `x`. -/
theorem leaf_high_range_floor_mono {T x : ℝ} (hTx : T ≤ x) :
    ⌊T⌋₊ ≤ ⌊x⌋₊ := by
  exact Nat.floor_le_floor hTx

/-- LEAF. This is the coefficient sum difference identity: for `a ≤ b`, the
prefix sum up to `b` minus the prefix sum up to `a` equals the sum over the
interval `(a, b]`. -/
theorem leaf_high_range_coeff_sum_difference (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) {a b : ℕ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc 0 b, coeff χ m) - (∑ m ∈ Finset.Ioc 0 a, coeff χ m) =
      ∑ m ∈ Finset.Ioc a b, coeff χ m := by
  rw [← Finset.sum_Ioc_consecutive (coeff χ) (Nat.zero_le a) hab]
  ring

/-- LEAF. This is the zero sum difference identity: subtracting the weighted
zero sum at `T` from the weighted zero sum at `x` gives the weighted sum of
the power difference divided by the ordinate. -/
theorem leaf_high_range_zero_sum_difference (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (T x : ℝ) :
    (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
        (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ)) =
      ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

/-- LEAF. This is the explicit formula difference estimate evaluated between
the base point `T` and an endpoint `x ≥ 2 * T`: it supplies a uniform
constant and a finite zero set such that the interval coefficient sum plus
the weighted power difference is bounded by the stated endpoint error. -/
theorem leaf_high_range_difference_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, IsZeroSet χ T Z ∧
        ∀ x : ℝ, 2 ≤ x → T ≤ x → 2 * T ≤ x →
          ‖(∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
            ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ)‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, hdiff⟩ := leaf_P10_explicit_formula_difference
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT
  obtain ⟨Z, hZ, hbd⟩ := hdiff q χ hχ T hT
  refine ⟨Z, hZ, ?_⟩
  intro x hx hTx _
  exact hbd T x hT hTx le_rfl

/-- Assembly of the upper range estimate from the five new leaves: take the
zero set and constant from the difference bound leaf, match the given zero set
by uniqueness, choose as center the prefix plus zero sum evaluated at `T`,
and rewrite the difference with the two finite sum difference identities. -/
theorem leaf_fixed_height_high_range_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x → 2 * T ≤ x →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, hdiff⟩ := leaf_high_range_difference_bound
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT Z hZ
  obtain ⟨Z0, hZ0, hbd⟩ := hdiff q χ hχ T hT
  have hZeq : Z = Z0 := leaf_high_range_zero_set_unique χ hZ hZ0
  let b : ℂ := (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
    (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))
  refine ⟨b, ?_⟩
  intro x hx hTx h2Tx
  rw [hZeq]
  have hfloor : ⌊T⌋₊ ≤ ⌊x⌋₊ := leaf_high_range_floor_mono hTx
  have hcoeff := leaf_high_range_coeff_sum_difference q χ hfloor
  have hzero := leaf_high_range_zero_sum_difference q χ Z0 T x
  have hgoal :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b =
        (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          ∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
    dsimp only [b]
    calc
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
          ((∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
            (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) =
        ((∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) -
          (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m)) +
          ((∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
            (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) := by ring
      _ = (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          ∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
            rw [hcoeff, hzero]
  rw [hgoal]
  exact hbd x hx hTx h2Tx

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
