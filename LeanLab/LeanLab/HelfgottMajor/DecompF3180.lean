import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le_one
import LeanLab.HelfgottMajor.Conductor669

/-!
# Split of the conductors `13` to `17` band multiplicity bound

FREE-nv-nemotron task3180. This file imports the target module and does not edit it.
The target bounds the multiplicity of every strip zero in the short window
`(1, 2πe / q]` for a primitive character whose conductor is between `13` and `17`.
The finite conductor range reduces the target to five cases.

The modulus `14` case is vacuous because no primitive character has modulus `14`.
The other four cases fix the modulus at `13`, `15`, `16`, or `17`. Each is one
multiplicity estimate in a fixed low conductor case and is strictly easier than the
range statement. The assembly has the target statement character for character and
is proved from the five case leaves with no gap of its own.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF. Conductor `13` fixes the modulus in the short band window. Every strip zero of
`L(·, χ)` with imaginary part in `(1, 2πe / 13]` has multiplicity at most one. -/
theorem band_above_one_mult_level_thirteen_F3180
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 := by
  subst hq
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hT : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (13 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 13)]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hband : ((13 : ℕ) : ℝ) * (2 * Real.pi * Real.exp 1 / (13 : ℝ)) ≤
      2 * Real.pi * Real.exp 1 := by
    have hcancel : (13 : ℝ) * (2 * Real.pi * Real.exp 1 / (13 : ℝ)) =
        2 * Real.pi * Real.exp 1 := by
      field_simp
    rw [show ((13 : ℕ) : ℝ) = (13 : ℝ) by norm_num, hcancel]
  exact book_count_band_above_one_mult_le_one χ hχ hT hband

/-- No character of modulus `14` is primitive, because every such character factors through
modulus `7`. This closes the empty modulus `14` case without creating a leaf with impossible
hypotheses. -/
private lemma no_primitive_fourteen_F3180 (χ : DirichletCharacter ℂ q) (hq : q = 14) :
    ¬ χ.IsPrimitive := by
  subst hq
  exact LeanLab.HelfgottMajor.Conductor669.not_primitive_fourteen χ

/-- LEAF. Conductor `15` fixes the modulus in the short band window. Every strip zero of
`L(·, χ)` with imaginary part in `(1, 2πe / 15]` has multiplicity at most one. -/
theorem band_above_one_mult_level_fifteen_F3180
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 := by
  subst hq
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hT : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (15 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 15)]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hband : ((15 : ℕ) : ℝ) * (2 * Real.pi * Real.exp 1 / (15 : ℝ)) ≤
      2 * Real.pi * Real.exp 1 := by
    have hcancel : (15 : ℝ) * (2 * Real.pi * Real.exp 1 / (15 : ℝ)) =
        2 * Real.pi * Real.exp 1 := by
      field_simp
    rw [show ((15 : ℕ) : ℝ) = (15 : ℝ) by norm_num, hcancel]
  exact book_count_band_above_one_mult_le_one χ hχ hT hband

/-- LEAF. Conductor `16` fixes the modulus in the short band window. Every strip zero of
`L(·, χ)` with imaginary part in `(1, 2πe / 16]` has multiplicity at most one. -/
theorem band_above_one_mult_level_sixteen_F3180
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 := by
  subst hq
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hT : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (16 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hband : ((16 : ℕ) : ℝ) * (2 * Real.pi * Real.exp 1 / (16 : ℝ)) ≤
      2 * Real.pi * Real.exp 1 := by
    have hcancel : (16 : ℝ) * (2 * Real.pi * Real.exp 1 / (16 : ℝ)) =
        2 * Real.pi * Real.exp 1 := by
      field_simp
    rw [show ((16 : ℕ) : ℝ) = (16 : ℝ) by norm_num, hcancel]
  exact book_count_band_above_one_mult_le_one χ hχ hT hband

/-- LEAF. Conductor `17` fixes the modulus in the short band window. Every strip zero of
`L(·, χ)` with imaginary part in `(1, 2πe / 17]` has multiplicity at most one. -/
theorem band_above_one_mult_level_seventeen_F3180
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 := by
  subst hq
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hT : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (17 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 17)]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hband : ((17 : ℕ) : ℝ) * (2 * Real.pi * Real.exp 1 / (17 : ℝ)) ≤
      2 * Real.pi * Real.exp 1 := by
    have hcancel : (17 : ℝ) * (2 * Real.pi * Real.exp 1 / (17 : ℝ)) =
        2 * Real.pi * Real.exp 1 := by
      field_simp
    rw [show ((17 : ℕ) : ℝ) = (17 : ℝ) by norm_num, hcancel]
  exact book_count_band_above_one_mult_le_one χ hχ hT hband

/-- Assembly of the conductors `13` to `17` band multiplicity bound. The integer interval
has only five possible conductors, and the corresponding fixed-conductor leaves give the
desired estimate in each case. -/
theorem book_count_band_above_one_mult_le_one_level_le_seventeen_F3180
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq13 : 13 ≤ q) (hq17 : q ≤ 17) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 := by
  have hcases : q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 := by omega
  rcases hcases with h | h | h | h | h
  · subst h
    exact band_above_one_mult_level_thirteen_F3180 χ hχ rfl
  · subst h
    exact absurd hχ (no_primitive_fourteen_F3180 χ rfl)
  · subst h
    exact band_above_one_mult_level_fifteen_F3180 χ hχ rfl
  · subst h
    exact band_above_one_mult_level_sixteen_F3180 χ hχ rfl
  · subst h
    exact band_above_one_mult_level_seventeen_F3180 χ hχ rfl

#print axioms book_count_band_above_one_mult_le_one_level_le_seventeen_F3180

end LeanLab.HelfgottMajor.ZeroCount1623
