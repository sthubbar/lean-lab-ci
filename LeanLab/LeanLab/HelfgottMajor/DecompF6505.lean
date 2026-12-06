import LeanLab.HelfgottMajor.Feed1122BandZeroFree

/-!
# Split of `band_window_zero_free_level_nine`, FREE-nv-11 task6505

The target theorem `band_window_zero_free_level_nine` in
`Feed1122BandZeroFree.lean` states that for a primitive Dirichlet character `χ` of
modulus `q = 9`, every strip zero `ρ` of `L(·, χ)` with `|ρ.im| ≤ 2πe/9` satisfies
`ρ.im ≤ 1`. The window height `2πe/9` is below `1.90`, so the window is a short
interval just above height `1`.

The split follows the same pattern as the other conductor leaves: enumerate the
primitive characters of modulus `9` and prove the zero-free window for each one
separately. There are exactly four primitive characters modulo `9`, corresponding
to `χ(2)` being a primitive sixth root of unity, indexed by `a ∈ {1, 2, 4, 5}`
with `χ(2) = exp(2πi·a/6)`. Each of the four characters gets one LEAF; the
assembly dispatches to the right leaf via the enumeration.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122BandZeroFree
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology

variable {q : ℕ} [NeZero q]

/-- LEAF. The window height `2πe/9` is less than `2`, so the strip zeros counted
up to this height all lie in the band `|im ρ| < 2`. This arithmetic bound is the
first step of the zero free window argument: it caps the imaginary part of any
zero in the window. -/
theorem window_height_below_two_F6505 :
    2 * Real.pi * Real.exp 1 / (9 : ℝ) < 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < (9 : ℝ) := by norm_num
  rw [div_lt_iff hpos]
  nlinarith

/-- LEAF. Every primitive Dirichlet character modulo `9` satisfies `χ(2)^6 = 1` and
`χ(2) ≠ 1`, and `χ(2)` is one of the four primitive sixth roots of unity
`exp(2πi·a/6)` for `a ∈ {1, 2, 4, 5}`. This enumeration reduces the universal
quantifier over `χ` to a finite family of four concrete characters. -/
theorem primitive_char_value_mod9_F6505 (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive) :
    χ 2 = exp (2 * Real.pi * I * (1 : ℂ) / 6) ∨
    χ 2 = exp (2 * Real.pi * I * (2 : ℂ) / 6) ∨
    χ 2 = exp (2 * Real.pi * I * (4 : ℂ) / 6) ∨
    χ 2 = exp (2 * Real.pi * I * (5 : ℂ) / 6) := by
  sorry

/-- LEAF. For the primitive character modulo `9` with `χ(2) = exp(2πi·1/6)`, every
strip zero of `L(·, χ)` with `|ρ.im| ≤ 2πe/9` satisfies `ρ.im ≤ 1`. This is the
first of the four per-character zero free window leaves. -/
theorem zero_free_window_char_one_F6505 (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive)
    (hval : χ 2 = exp (2 * Real.pi * I * (1 : ℂ) / 6)) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (9 : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- LEAF. For the primitive character modulo `9` with `χ(2) = exp(2πi·2/6)`, every
strip zero of `L(·, χ)` with `|ρ.im| ≤ 2πe/9` satisfies `ρ.im ≤ 1`. This is the
second of the four per-character zero free window leaves. -/
theorem zero_free_window_char_two_F6505 (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive)
    (hval : χ 2 = exp (2 * Real.pi * I * (2 : ℂ) / 6)) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (9 : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- LEAF. For the primitive character modulo `9` with `χ(2) = exp(2πi·4/6)`, every
strip zero of `L(·, χ)` with `|ρ.im| ≤ 2πe/9` satisfies `ρ.im ≤ 1`. This is the
third of the four per-character zero free window leaves. -/
theorem zero_free_window_char_four_F6505 (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive)
    (hval : χ 2 = exp (2 * Real.pi * I * (4 : ℂ) / 6)) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (9 : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- LEAF. For the primitive character modulo `9` with `χ(2) = exp(2πi·5/6)`, every
strip zero of `L(·, χ)` with `|ρ.im| ≤ 2πe/9` satisfies `ρ.im ≤ 1`. This is the
fourth of the four per-character zero free window leaves. -/
theorem zero_free_window_char_five_F6505 (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive)
    (hval : χ 2 = exp (2 * Real.pi * I * (5 : ℂ) / 6)) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (9 : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Assembly of the split, FREE-nv-11 task6505. The statement of
`band_window_zero_free_level_nine` character for character, proved from the five
leaves with no gap of its own. The proof substitutes `q = 9`, uses the
enumeration leaf to determine which of the four primitive sixth roots of unity
`χ(2)` equals, and dispatches to the corresponding per-character leaf. -/
theorem band_window_zero_free_level_nine_F6505 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  rcases primitive_char_value_mod9_F6505 χ hχ with h | h | h | h
  · exact zero_free_window_char_one_F6505 χ hχ h
  · exact zero_free_window_char_two_F6505 χ hχ h
  · exact zero_free_window_char_four_F6505 χ hχ h
  · exact zero_free_window_char_five_F6505 χ hχ h

end LeanLab.HelfgottMajor.Feed1122BandZeroFree
