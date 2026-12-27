import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy
import LeanLab.KumchevLiu2007.P10FiniteZeros923

/-!
Leaf split for `leaf_P10_explicit_formula_difference`. The target asks for a
uniform constant `D`, a finite zero set for each primitive character and
height, and the difference bound. The split separates the existence of the
finite zero set, the coefficient sum estimate, and the zero sum estimate.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-- LEAF: This leaf supplies the finite zero set `Z` of the stated strip and
height at most `T` for each primitive character and each `T ≥ 2`, with no
bound on the zero sum. -/
theorem leaf_P10_explicit_formula_zero_set_exists :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, IsZeroSet χ T Z := by
  intro q _ χ hχ T _
  classical
  have hz := Task923.finite_critical_strip_zeros q χ hχ T
  refine ⟨hz.toFinset, ?_⟩
  intro ρ
  exact hz.mem_toFinset

#print axioms leaf_P10_explicit_formula_zero_set_exists

/-- LEAF: This leaf is the coefficient sum estimate alone: the sum of
`coeff χ m` over the interval `(⌊x⌋, ⌊x'⌋]` is bounded by `D` times the
stated expression, with no zero sum inside the norm. -/
theorem leaf_P10_explicit_formula_coeff_sum_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ x x' : ℝ, 2 ≤ x → x ≤ x' → T ≤ x →
        ‖∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m‖ ≤
          D * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
  sorry

/-- LEAF: This leaf is the zero sum estimate alone: for every finite zero set
`Z` with `IsZeroSet χ T Z`, the weighted sum of `(x' ^ ρ - x ^ ρ) / ρ` is
bounded by `D` times the stated expression, with no coefficient sum inside
the norm. -/
theorem leaf_P10_explicit_formula_zero_sum_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ x x' : ℝ, 2 ≤ x → x ≤ x' → T ≤ x →
          ‖∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ≤
            D * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
  sorry

/-- The stated difference bound follows from the three leaves: take `D` to be
the sum of the two constants, choose the zero set from the existence leaf,
and apply the triangle inequality to the two sum estimates. -/
theorem leaf_P10_explicit_formula_difference_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, IsZeroSet χ T Z ∧
        ∀ x x' : ℝ, 2 ≤ x → x ≤ x' → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m) +
            ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ≤
          D * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
  obtain ⟨Dc, hDc0, hc⟩ := leaf_P10_explicit_formula_coeff_sum_bound
  obtain ⟨Dz, hDz0, hz⟩ := leaf_P10_explicit_formula_zero_sum_bound
  refine ⟨Dc + Dz, add_nonneg hDc0 hDz0, ?_⟩
  intro q _ χ hχ T hT
  obtain ⟨Z, hZ⟩ := leaf_P10_explicit_formula_zero_set_exists q χ hχ T hT
  refine ⟨Z, hZ, ?_⟩
  intro x x' hx hxx hTx
  have hc' := hc q χ hχ T hT x x' hx hxx hTx
  have hz' := hz q χ hχ T hT Z hZ x x' hx hxx hTx
  calc
    ‖(∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m) +
        ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖
        ≤ ‖∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m‖ +
          ‖∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ :=
          norm_add_le _ _
    _ ≤ Dc * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) +
          Dz * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) :=
          add_le_add hc' hz'
    _ = (Dc + Dz) * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
          ring

end LeanLab.KumchevLiu2007.BlockSplit628.P10
