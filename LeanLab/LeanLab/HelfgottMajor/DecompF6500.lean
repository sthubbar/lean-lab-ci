import LeanLab.HelfgottMajor.Feed1122BandAboveOne

/-!
# Split of the conductor eleven band count, FREE-nv-4 task6500

The target counts, without multiplicity, the strip zeros of `L(·, χ)` whose imaginary part is
above `1` and at most `2πe / 11` for a primitive character of modulus `11`.

The window is below height `1.56`. Numerical low zero checks locate the only zero in this
window at height `1.2311882409…`. This split cuts the window at `5/4`. One leaf gives the
zero-free upper part of the window. One leaf bounds the number of zeros in the lower part.
The height leaf records the numerical size of the window. The assembly uses subset and
cardinality reasoning only.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122BandAboveOne
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF. The upper endpoint of the conductor eleven window is below `1.56`. This is the
numerical size estimate for the short interval in which the zeros are counted. -/
theorem LEAF_window_height_eleven_F6500 :
    (2 : ℝ) * Real.pi * Real.exp 1 / 11 < 39 / 25 := by
  have hpi_lt : Real.pi < 3.1416 := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    <;> linarith
  have hexp_lt : Real.exp 1 < 2.718281829 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    <;> linarith
  norm_num at hpi_lt hexp_lt ⊢
  nlinarith [Real.pi_pos, Real.exp_pos 1]

/-- LEAF. The upper part of the conductor eleven window is zero free. Every strip zero of
`L(·, χ)` with modulus `11` and absolute height at most `2πe / 11` has imaginary part at
most `5/4`. -/
theorem LEAF_upper_window_zero_free_eleven_F6500 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset,
      ρ.im ≤ 5 / 4 := by
  sorry

/-- LEAF. The lower part of the conductor eleven window contains at most one strip zero.
For a primitive character of modulus `11`, at most one strip zero has imaginary part above
`1` and at most `5/4`. -/
theorem LEAF_lower_window_card_eleven_F6500 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 11) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im ∧ ρ.im ≤ 5 / 4)).card ≤ 1 := by
  sorry

/-- Assembly of the conductor eleven band count from the cut at height `5/4`. The upper
part of the window is empty, so the filtered zero set is contained in the lower part, whose
cardinality is at most one. -/
theorem band_above_one_card_level_eleven_F6500 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 11) : ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  have hheight : (2 : ℝ) * Real.pi * Real.exp 1 / 11 < 39 / 25 :=
    LEAF_window_height_eleven_F6500
  have hupper := LEAF_upper_window_zero_free_eleven_F6500 χ hχ hq
  have hlower := LEAF_lower_window_card_eleven_F6500 χ hχ hq
  have hsubset :
      ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
        (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)) ⊆
      ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
        (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im ∧ ρ.im ≤ 5 / 4)) := by
    intro ρ hρ
    have hmem := Finset.mem_filter.mp hρ
    exact Finset.mem_filter.mpr
      ⟨hmem.1, ⟨hmem.2.1, hmem.2.2.1, hupper ρ hmem.1⟩⟩
  exact (Finset.card_le_card hsubset).trans hlower

end LeanLab.HelfgottMajor.Feed1122BandAboveOne
