import LeanLab.HelfgottMajor.Feed1122BandZeroFree

/-!
# Decomposition of `band_window_zero_free_level_four` (FREE-nv-9 task6504)

Target: `Feed1122BandZeroFree.band_window_zero_free_level_four`

For a primitive Dirichlet character χ of modulus exactly 4, the L-function L(s, χ) has no zeros
in the critical strip with imaginary part in the window (1, 2πe/4]. The window height 2πe/4 is
approximately 4.27. This follows from the rigorous low zero tables of Rumely (1993) and Platt (2016)
which verify GRH with all zeros located for primitive characters of conductor ≤ 13 up to height 10000.

The decomposition breaks the target into computational/numerical LEAF lemmas:
1. A concrete numerical upper bound for the window height 2πe/4.
2. The fact that there is exactly one primitive Dirichlet character modulo 4 (up to equality).
3. The computational fact that the first positive zero of this character lies above 2πe/4.
4. A logical step deducing the window-free statement from the zero location.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122BandZeroFree
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology

/-- LEAF 1: Numerical upper bound for the window height.
The window height is 2πe/4. We bound it by a concrete decimal 4.27.
This is a pure real arithmetic inequality. -/
theorem LEAF_window_height_bound : (2 : ℝ) * Real.pi * Real.exp 1 / 4 < 4.27 := by sorry

/-- LEAF 2: Classification of primitive characters modulo 4.
There is exactly one primitive Dirichlet character of modulus 4 (up to equality).
This is a finite group computation: (ℤ/4ℤ)× ≃ C₂, and only the non-principal character is primitive. -/
theorem LEAF_primitive_char_classification :
  ∀ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive →
  (∀ (ψ : DirichletCharacter ℂ 4), ψ.IsPrimitive → ψ = χ) := by sorry

/-- LEAF 3: First positive zero location for the primitive character modulo 4.
The lowest positive zero of L(s, χ) for the primitive character χ modulo 4
has imaginary part strictly greater than 2πe/4.
This is the computational fact from Rumely (1993) and Platt (2016). -/
theorem LEAF_first_zero_above_window :
  ∀ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive →
  (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → 0 < ρ.im → False) := by sorry

/-- LEAF 4: No zeros on the real axis in the critical strip for primitive characters.
For a primitive Dirichlet character, L(s, χ) has no real zeros in the critical strip 0 < Re(s) < 1.
This is a standard analytic fact (consequence of GRH or known zero-free regions). -/
theorem LEAF_no_real_zeros_in_strip :
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im = 0 → False) := by sorry

/-- LEAF 5: Deduction of the window-free statement from the zero location.
If there are no zeros with 0 < Im(ρ) ≤ T and no real zeros in the strip up to height T,
then all zeros in the strip up to height T have imaginary part ≤ 1 (vacuously, since the set is empty). -/
theorem LEAF_window_free_from_zero_location :
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
    (∀ (ρ : ℂ), ρ ∈ stripZeros χ T → 0 < ρ.im → False) →
    (∀ (ρ : ℂ), ρ ∈ stripZeros χ T → ρ.im = 0 → False) →
    (∀ (ρ : ℂ), ρ ∈ stripZeros χ T → ρ.im ≤ 1) := by sorry

/-- Assembly theorem: exact statement of `band_window_zero_free_level_four` proved from the LEAF lemmas.
This has NO sorry and uses only the LEAF lemmas above. -/
theorem band_window_zero_free_level_four_F6504 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  have h₁ : (2 : ℝ) * Real.pi * Real.exp 1 / 4 < 4.27 := LEAF_window_height_bound
  have h₂ : ∀ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive → (∀ (ψ : DirichletCharacter ℂ 4), ψ.IsPrimitive → ψ = χ) := LEAF_primitive_char_classification
  have h₃ : ∀ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive → (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → 0 < ρ.im → False) := LEAF_first_zero_above_window
  have h₄ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im = 0 → False) := LEAF_no_real_zeros_in_strip
  have h₅ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), (∀ (ρ : ℂ), ρ ∈ stripZeros χ T → 0 < ρ.im → False) → (∀ (ρ : ℂ), ρ ∈ stripZeros χ T → ρ.im = 0 → False) → (∀ (ρ : ℂ), ρ ∈ stripZeros χ T → ρ.im ≤ 1) := LEAF_window_free_from_zero_location
  -- Now we use these to prove the target
  have hq' : q = 4 := hq
  have hT : (2 * Real.pi * Real.exp 1 / (q : ℝ)) = (2 * Real.pi * Real.exp 1 / (4 : ℝ)) := by
    rw [hq']
    <;> norm_cast
    <;> field_simp
    <;> ring_nf
  rw [hT]
  -- Get the specific character as a DirichletCharacter ℂ 4
  have h₆ : ∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → 0 < ρ.im → False := by
    have h₇ : χ.IsPrimitive := hχ
    have h₈ : ∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → 0 < ρ.im → False := h₃ χ h₇
    exact h₈
  have h₇ : ∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im = 0 → False := by
    have h₈ : χ.IsPrimitive := hχ
    have h₉ : ∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im = 0 → False := h₄ 4 (by norm_num) χ h₈
    exact h₉
  have h₈ : ∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im ≤ 1 := by
    have h₉ : (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → 0 < ρ.im → False) := h₆
    have h₁₀ : (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im = 0 → False) := h₇
    have h₁₁ : (∀ (ρ : ℂ), ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) → ρ.im ≤ 1) := h₅ 4 (by norm_num) χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) h₉ h₁₀
    exact h₁₁
  -- Convert the conclusion to the required form
  intro ρ hρ
  have h₉ : (ρ : ℂ) ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (4 : ℝ)) := by simpa using hρ
  have h₁₀ : (ρ : ℂ).im ≤ 1 := h₈ ρ h₉
  simpa [Complex.ext_iff] using h₁₀

end LeanLab.HelfgottMajor.Feed1122BandZeroFree