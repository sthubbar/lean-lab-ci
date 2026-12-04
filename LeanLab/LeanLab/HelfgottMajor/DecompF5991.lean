import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
Split of `seventeen_grid_lower` of `SPLIT_critical_zero_height_grid.lean`,
FREE-nv-14 task5991. No existing file is edited.

The target bounds `‖L(1/2 + (2k+1) h i, χ)‖` from below by `8/1000` for `χ` primitive
modulo `17`, `k < 64`, `h = 763/256000`. This is a numerical grid lower bound on the
critical line. The split decomposes it into: grid arithmetic, a character
enumeration lemma, and a per-character numerical bound leaf. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set Real

variable {q : ℕ} [NeZero q]

/-- LEAF. The grid step `h = 763 / 256000` is positive and every grid point
`(2k+1) * h` for `k < 64` lies in the open interval `(0, 1)`. This is the arithmetic
step that places all grid points inside the critical segment `0 < t ≤ 1`. -/
theorem grid_points_in_unit_interval (k : ℕ) (hk : k < 64) :
    (0 : ℝ) < (2 * k + 1 : ℝ) * (763 / 256000 : ℝ) ∧
    (2 * k + 1 : ℝ) * (763 / 256000 : ℝ) ≤ 1 := by
  sorry

/-- LEAF. Every primitive Dirichlet character modulo `17` is determined by its value at `3`
(a primitive root modulo 17): there are exactly `15` such characters, indexed by
`a ∈ {1, …, 15}` with `χ(3) = exp(2πi·a/16)`. This is the character enumeration step that
reduces the universal quantifier over `χ` to a finite family of `15` concrete characters. -/
theorem primitive_chars_mod17_enum (χ : DirichletCharacter ℂ 17) (hχ : χ.IsPrimitive) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 15 ∧ χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16) := by
  sorry

/-- LEAF. For each of the `15` primitive characters modulo `17` (indexed by `a ∈ {1,…,15}`)
and each grid index `k < 64`, the L-function norm at the grid point is at least `8/1000`.
This is the certified numerical evaluation step: `15 × 64 = 960` interval evaluations,
each strictly easier than the universal target because `a` and `k` are concrete natural
numbers rather than an abstract character. -/
theorem lfunction_grid_bound_by_index (a k : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : k < 64)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := by
  sorry

/-- Assembly of the split, FREE-nv-14 task5991. The statement of `seventeen_grid_lower`
character for character, proved from the leaves with no gap of its own. -/
theorem seventeen_grid_lower_F5991 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : k < 64) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := by
  subst hq
  obtain ⟨a, ha1, ha2, hχval⟩ := primitive_chars_mod17_enum χ hχ
  exact lfunction_grid_bound_by_index a k ha1 ha2 hk χ hχval

end LeanLab.HelfgottMajor.B1129S3_czh
