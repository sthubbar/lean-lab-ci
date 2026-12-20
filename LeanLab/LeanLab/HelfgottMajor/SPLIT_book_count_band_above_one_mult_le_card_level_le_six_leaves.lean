import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le

/-!
# Zero free leaves behind the conductors `3`, `4`, `5` of the band above height one

`SPLIT_book_count_band_above_one_mult_le_card_level_le_six.lean` reduces the conductor block
`2` to `6` of the band above height one to three empty window statements at the conductors `3`,
`4` and `5`. Each empty window is a consequence of the zero free statement of P0014 page 38
display 4.26 at the same conductor, used in the band of P0014 Part IV page 431: no zero of
`L(·, χ)` in the open strip has imaginary part in `(1, 2πe / q]`. The three zero free statements
are the LEAVES of this file, and the empty windows are proved from them.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF: P0014 page 38 display 4.26 at `q = 3`, the low zero table behind the band of P0014
Part IV page 431, Rumely 1993 and Platt 2016. HARD. For a primitive character of modulus
exactly `3`, `L(·, χ)` has no zero of the open strip with imaginary part in `(1, 2πe / 3]`.
Numerically the first zero of `L(s, χ₋₃)` is at height about `8.04`; a certified zero
verification by the argument principle or a Turing method on the rectangle is the missing
input. -/
theorem card6_window_no_zero_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 < ρ.im → ρ.im ≤ 2 * Real.pi * Real.exp 1 / (3 : ℝ) → False := by
  sorry

/-- The window `(1, 2πe / 3]` is empty for a primitive character modulo `3`, from the zero
free leaf `card6_window_no_zero_three`. -/
theorem card6_window_empty_three_of_no_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  apply Finset.filter_false_of_mem
  intro ρ hρ hc
  obtain ⟨hz, hre0, hre1, himT⟩ := (stripZeros_finite χ _).mem_toFinset.mp hρ
  rw [abs_of_nonneg hc.1] at himT
  exact card6_window_no_zero_three χ hχ hq ρ hz hre0 hre1 hc.2 (by simpa [hq] using himT)

/-- LEAF: P0014 page 38 display 4.26 at `q = 4`, the low zero table behind the band of P0014
Part IV page 431, Rumely 1993 and Platt 2016. HARD. For a primitive character of modulus
exactly `4`, `L(·, χ)` has no zero of the open strip with imaginary part in `(1, 2πe / 4]`.
Numerically the first zero of `L(s, χ₋₄)` is at height about `6.02`; a certified zero
verification by the argument principle or a Turing method on the rectangle is the missing
input. -/
theorem card6_window_no_zero_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 < ρ.im → ρ.im ≤ 2 * Real.pi * Real.exp 1 / (4 : ℝ) → False := by
  sorry

/-- The window `(1, 2πe / 4]` is empty for a primitive character modulo `4`, from the zero
free leaf `card6_window_no_zero_four`. -/
theorem card6_window_empty_four_of_no_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  apply Finset.filter_false_of_mem
  intro ρ hρ hc
  obtain ⟨hz, hre0, hre1, himT⟩ := (stripZeros_finite χ _).mem_toFinset.mp hρ
  rw [abs_of_nonneg hc.1] at himT
  exact card6_window_no_zero_four χ hχ hq ρ hz hre0 hre1 hc.2 (by simpa [hq] using himT)

/-- LEAF: P0014 page 38 display 4.26 at `q = 5`, the low zero table behind the band of P0014
Part IV page 431, Rumely 1993 and Platt 2016. HARD. For a primitive character of modulus
exactly `5`, `L(·, χ)` has no zero of the open strip with imaginary part in `(1, 2πe / 5]`.
Numerically no zero of the three primitive `L`-functions on the critical line has ordinate in
that window; a certified zero verification by the argument principle or a Turing method on the
rectangle is the missing input. -/
theorem card6_window_no_zero_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 < ρ.im → ρ.im ≤ 2 * Real.pi * Real.exp 1 / (5 : ℝ) → False := by
  sorry

/-- The window `(1, 2πe / 5]` is empty for a primitive character modulo `5`, from the zero
free leaf `card6_window_no_zero_five`. -/
theorem card6_window_empty_five_of_no_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  apply Finset.filter_false_of_mem
  intro ρ hρ hc
  obtain ⟨hz, hre0, hre1, himT⟩ := (stripZeros_finite χ _).mem_toFinset.mp hρ
  rw [abs_of_nonneg hc.1] at himT
  exact card6_window_no_zero_five χ hχ hq ρ hz hre0 hre1 hc.2 (by simpa [hq] using himT)

end LeanLab.HelfgottMajor.ZeroCount1623
