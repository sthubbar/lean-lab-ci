import LeanLab.KumchevLiu2007.SPLIT_leaf_fixed_height_high_range

/-!
Leaf split for `leaf_fixed_height_low_range`. The statement covers the
initial range from `T` to `2 * T`. The work is cut into the algebraic
identities that move the base point from `T` to the endpoint, the uniqueness
of a finite zero set with the prescribed members, and the analytic estimate
bounding the combined increment by the error envelope. The assembly takes
the center at the base point `T` and closes with no extra analytic input.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open LeanLab.PerelliPintz1992.Section6 (zeroTruncation mem_zeroTruncation)
open scoped Classical

/-- LEAF. The coefficient part of the base point shift: the centered
von Mangoldt prefix at `x` minus the prefix at `T` is the prefix sum over
the consecutive interval of integers. This is the summation-split step that
moves the base point from `T` to `x` for the integer part. -/
theorem leaf_low_range_coeff_increment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T x : ℝ} (hTx : T ≤ x) :
    (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) - (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) =
      ∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m := by
  exact leaf_high_range_coeff_sum_difference q χ (Nat.floor_le_floor hTx)

/-- LEAF. The zero part of the base point shift: the multiplicity-weighted
zero sum at `x` minus the sum at `T` is the exponentiated difference sum.
This is the same reindexing for the zero contribution, and needs no
analytic input. -/
theorem leaf_low_range_zero_increment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : Finset ℂ) {T x : ℝ} :
    (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
      (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ)) =
    ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
  exact leaf_high_range_zero_sum_difference q χ Z T x

/-- LEAF. The zero set with the prescribed membership predicate is unique:
any two finite sets of zeros up to the same height `T` coincide. This is the
transfer step that lets a zero set supplied by one construction stand in for
the zero set given as a hypothesis. -/
theorem leaf_low_range_zero_set_unique {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (Z Z₀ : Finset ℂ) (hZ : IsZeroSet χ T Z) (hZ₀ : IsZeroSet χ T Z₀) :
    Z = Z₀ := by
  exact leaf_high_range_zero_set_unique χ hZ hZ₀

/-- LEAF. The low range increment bound, the analytic core: there is a
uniform constant so that for every primitive character, every height at
least two and every finite zero set up to that height, the combined
integer-prefix and zero-sum increment from `T` to the endpoint `x`, with
`T ≤ x ≤ 2 * T`, is bounded by the error envelope at `x`. No endpoint-independent
center is required, only the increment, which is what makes this strictly
easier than the centered statement. -/
theorem leaf_low_range_difference_formula_low :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∃ Z₀ : Finset ℂ, IsZeroSet χ T Z₀ ∧
        ∀ x : ℝ, 2 ≤ x → T ≤ x → x ≤ 2 * T →
          ‖(∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
            ∑ ρ ∈ Z₀, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ)‖ ≤
            D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, hdiff⟩ := leaf_P10_explicit_formula_difference
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT
  obtain ⟨Z, hZ, hbd⟩ := hdiff q χ hχ T hT
  refine ⟨Z, hZ, ?_⟩
  intro x _ hTx _
  exact hbd T x hT hTx le_rfl

/-- Assembly of the low range step from the leaf split. Take the center at
the base point `T`; the remainder is the combined increment, which the two
identity leaves rewrite and the increment leaf bounds by the envelope. The
endpoint-independent constant is the increment constant. -/
theorem leaf_fixed_height_low_range_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x → x ≤ 2 * T →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, hdiff⟩ := leaf_low_range_difference_formula_low
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT Z hZ
  refine ⟨(∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
    (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ)), ?_⟩
  intro x hx hTx hx2T
  have h1 := leaf_low_range_coeff_increment χ hTx
  have h2 := leaf_low_range_zero_increment χ Z (T := T) (x := x)
  have hcomb :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
          ((∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) =
        (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
    rw [← h1, ← h2]
    ring
  rw [hcomb]
  obtain ⟨Z₀, hZ₀, hbd⟩ := hdiff q χ hχ T hT
  have hZZ : Z = Z₀ := leaf_low_range_zero_set_unique χ T Z Z₀ hZ hZ₀
  rw [hZZ]
  exact hbd x hx hTx hx2T

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
