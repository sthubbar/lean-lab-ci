import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
# Split of the seventeen grid upper third quarter bound, FREE-nv-4 task6103

The target `seventeen_grid_upper_third_quarter_F5994` in `DecompF5994.lean` states that for a
primitive Dirichlet character `χ` modulo `17` and every `k` with `50 ≤ k < 75`, the norm of
`L(1/2 + t i, χ)` at `t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`. This is a
certified numerical grid bound over `25` points in the third quarter.

The split decomposes it into: grid arithmetic (already proved), a character
enumeration lemma (reused), and a per-character numerical bound leaf for the 25 grid points.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set Real

variable {q : ℕ} [NeZero q]

/-- LEAF. Every primitive Dirichlet character modulo `17` is determined by its value at `3`
(a primitive root modulo 17): there are exactly `15` such characters, indexed by
`a ∈ {1, …, 15}` with `χ(3) = exp(2πi·a/16)`. This is the character enumeration step that
reduces the universal quantifier over `χ` to a finite family of `15` concrete characters. -/
theorem primitive_chars_mod17_enum (χ : DirichletCharacter ℂ 17) (hχ : χ.IsPrimitive) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 15 ∧ χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16) := by
  sorry

/-- LEAF. For each of the `15` primitive characters modulo `17` (indexed by `a ∈ {1,…,15}`)
and each grid index `k` with `50 ≤ k < 75`, the L-function norm at the grid point is at
least `8/1000`. This is the certified numerical evaluation step: `15 × 25 = 375` interval
evaluations, each strictly easier than the universal target because `a` and `k` are concrete
natural numbers rather than an abstract character. -/
theorem lfunction_grid_bound_third_quarter_by_index (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 50 ≤ k) (hk' : k < 75)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- Assembly of the third quarter split, FREE-nv-4 task6103. The statement of
`seventeen_grid_upper_third_quarter_F5994` character for character, proved from the leaves
with no gap of its own. -/
theorem seventeen_grid_upper_third_quarter_F5994_F6103
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17) (k : ℕ)
    (hk : 50 ≤ k) (hk' : k < 75) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  obtain ⟨a, ha1, ha2, hχval⟩ := primitive_chars_mod17_enum χ hχ
  exact lfunction_grid_bound_third_quarter_by_index a k ha1 ha2 hk hk' χ hχval

end LeanLab.HelfgottMajor.B1129S3_czh