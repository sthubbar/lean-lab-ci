import LeanLab.HelfgottMajor.DecompF10073

/-!
# Split of `zero_free_region_near_real_axis`

The target excludes zeros of the `L`-function of a primitive Dirichlet character `χ` modulo
`q ≥ 3` in the open critical strip with positive but small absolute imaginary part,
`0 < |Im ρ| < (1 / 10) / log q`.

The region is cut into six subregions:

* the left half `Re ρ ≤ 1 / 2`, split by the sign of `Im ρ`; the reflection of a zero across
  the centre of the critical strip (functional equation) is the mechanism here;
* the right half `1 / 2 < Re ρ < 1` with very small height `|Im ρ| < (1 / 20) / log q`, split
  by the sign of `Im ρ`; here a zero would be very close to the real axis;
* the right half with intermediate height
  `(1 / 20) / log q ≤ |Im ρ| < (1 / 10) / log q`, split by the sign of `Im ρ`; here the
  classical trigonometric inequality `3 + 4 cos t + cos (2 t) ≥ 0` on the logarithmic
  derivatives gives the exclusion.

The assembly `zero_free_region_near_real_axis_split` is a pure case analysis on the sign of
`Im ρ` and on whether `Re ρ ≤ 1 / 2` or `|Im ρ| < (1 / 20) / log q`.  Each leaf is a proper
subregion of the target statement and is strictly easier.  AI wrote this Lean code.
-/

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-! ### Left half of the critical strip -/

/-- LEAF. Left half with positive imaginary part.  A zero `ρ` with
`0 < Re ρ ≤ 1 / 2` and `0 < Im ρ < (1 / 10) / log q` is reflected by the functional equation
of the primitive character to a zero `1 - ρ` of the conjugate character in the right half with
the same positive imaginary part, where the right-half leaves exclude it. -/
theorem split_leaf_left_half_pos_im (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 / 2 → 0 < ρ.im → |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 hleft himpos himT
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    have hq : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq
  -- Missing analytic input: the zero-free region near the real axis for primitive Dirichlet
  -- L-functions (no zero with 0 < Re rho < 1 and 0 < |Im rho| < (1 / 10) / log q, c = 1/10). That
  -- statement is zero_free_region_near_real_axis in DecompF10073, where it is still sorryd
  -- (the whole strip exclusion remains an open input), and Mathlib proves non-vanishing only
  -- for Re >= 1, Re = 1 and Re <= 0. Citing it here would cite the parent of this split (NO CIRCLES).
  sorry

/-- LEAF. Left half with negative imaginary part.  This is the mirror of the positive
imaginary part piece under complex conjugation of the zeros: a zero `ρ` with
`0 < Re ρ ≤ 1 / 2` and `Im ρ < 0`, `|Im ρ| < (1 / 10) / log q`, is reflected by the functional
equation to a zero of the inverse character in the right half at the same negative height. -/
theorem split_leaf_left_half_neg_im (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 / 2 → ρ.im < 0 → |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 hleft himneg himT
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    have hq : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq
  -- Missing analytic input: the zero-free region near the real axis for primitive Dirichlet
  -- L-functions (no zero with 0 < Re rho < 1 and 0 < |Im rho| < (1 / 10) / log q, c = 1/10). That
  -- statement is zero_free_region_near_real_axis in DecompF10073, where it is still sorryd
  -- (the whole strip exclusion remains an open input), and Mathlib proves non-vanishing only
  -- for Re >= 1, Re = 1 and Re <= 0. Citing it here would cite the parent of this split (NO CIRCLES).
  sorry

/-! ### Right half of the critical strip, very small height -/

/-- LEAF. Right half above one half with positive imaginary part below `(1 / 20) / log q`.
A zero in this very narrow strip around the real axis has real part past the centre and
positive imaginary part, and the local argument on the real segment `[1 / 2, 1)` together with
the bound `1 / 20 < 1 / 10` is the estimate that rules it out.  This covers only the positive
imaginary half of the very small height region. -/
theorem split_leaf_right_half_small_pos_im (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 / 2 < ρ.re → 0 < ρ.im → |ρ.im| < (1 / 20 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 hright himpos himT
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    have hq : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq
  -- Missing analytic input: the zero-free region near the real axis for primitive Dirichlet
  -- L-functions (no zero with 0 < Re rho < 1 and 0 < |Im rho| < (1 / 10) / log q, c = 1/10). That
  -- statement is zero_free_region_near_real_axis in DecompF10073, where it is still sorryd
  -- (the whole strip exclusion remains an open input), and Mathlib proves non-vanishing only
  -- for Re >= 1, Re = 1 and Re <= 0. Citing it here would cite the parent of this split (NO CIRCLES).
  sorry

/-- LEAF. Right half above one half with negative imaginary part of absolute value below
`(1 / 20) / log q`.  This is the negative imaginary companion of the very small height piece;
the sign of the imaginary part is used only to select the half of the region. -/
theorem split_leaf_right_half_small_neg_im (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 / 2 < ρ.re → ρ.im < 0 → |ρ.im| < (1 / 20 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 hright himneg himT
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    have hq : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq
  -- Missing analytic input: the zero-free region near the real axis for primitive Dirichlet
  -- L-functions (no zero with 0 < Re rho < 1 and 0 < |Im rho| < (1 / 10) / log q, c = 1/10). That
  -- statement is zero_free_region_near_real_axis in DecompF10073, where it is still sorryd
  -- (the whole strip exclusion remains an open input), and Mathlib proves non-vanishing only
  -- for Re >= 1, Re = 1 and Re <= 0. Citing it here would cite the parent of this split (NO CIRCLES).
  sorry

/-! ### Right half of the critical strip, intermediate height -/

/-- LEAF. Right half above one half, positive imaginary part between `(1 / 20) / log q` and
`(1 / 10) / log q`.  The trigonometric nonnegativity `3 + 4 cos t + cos (2 t) ≥ 0` applied to
the real parts of the logarithmic derivatives of the `L`-functions at the zero, its conjugate
and square character gives an upper bound on the real part of the zero of the shape
`1 - κ / log q`; the explicit constant `κ` exceeds the threshold `(1 / 10) / log q`. -/
theorem split_leaf_right_half_mid_pos_im (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 / 2 < ρ.re → 0 < ρ.im → (1 / 20 : ℝ) / Real.log q ≤ |ρ.im| →
      |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 hright himpos himT
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    have hq : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq
  -- Missing analytic input: the zero-free region near the real axis for primitive Dirichlet
  -- L-functions (no zero with 0 < Re rho < 1 and 0 < |Im rho| < (1 / 10) / log q, c = 1/10). That
  -- statement is zero_free_region_near_real_axis in DecompF10073, where it is still sorryd
  -- (the whole strip exclusion remains an open input), and Mathlib proves non-vanishing only
  -- for Re >= 1, Re = 1 and Re <= 0. Citing it here would cite the parent of this split (NO CIRCLES).
  sorry

/-- LEAF. Right half above one half, negative imaginary part between `(1 / 20) / log q` and
`(1 / 10) / log q` in absolute value.  This is the negative imaginary companion of the
intermediate height piece in the right half, with the same logarithmic derivative estimate. -/
theorem split_leaf_right_half_mid_neg_im (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 / 2 < ρ.re → ρ.im < 0 → (1 / 20 : ℝ) / Real.log q ≤ |ρ.im| →
      |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 hright himneg himT
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    have hq : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq
  -- Missing analytic input: the zero-free region near the real axis for primitive Dirichlet
  -- L-functions (no zero with 0 < Re rho < 1 and 0 < |Im rho| < (1 / 10) / log q, c = 1/10). That
  -- statement is zero_free_region_near_real_axis in DecompF10073, where it is still sorryd
  -- (the whole strip exclusion remains an open input), and Mathlib proves non-vanishing only
  -- for Re >= 1, Re = 1 and Re <= 0. Citing it here would cite the parent of this split (NO CIRCLES).
  sorry

/-! ### Assembly -/

/-- The target `zero_free_region_near_real_axis`, assembled from the six region leaves by
case analysis on the sign of `Im ρ`, on `Re ρ ≤ 1 / 2`, and on the size of `|Im ρ|` relative
to `(1 / 20) / log q`. -/
theorem zero_free_region_near_real_axis_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 3 ≤ q) : ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < |ρ.im| → |ρ.im| < (1 / 10 : ℝ) / Real.log q → False := by
  intro ρ hz hre0 hre1 him0 himT
  have hlogq : 0 < Real.log (q : ℝ) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
    exact Real.log_pos hq1
  have hc20 : 0 < (1 / 20 : ℝ) / Real.log (q : ℝ) := by positivity
  have him_ne : ρ.im ≠ 0 := abs_pos.mp him0
  rcases lt_or_gt_of_ne him_ne with himneg | himpos
  · rcases le_or_gt ρ.re (1 / 2) with hleft | hright
    · exact split_leaf_left_half_neg_im q χ hχ hq ρ hz hre0 hre1 hleft himneg himT
    · by_cases hsmall : |ρ.im| < (1 / 20 : ℝ) / Real.log q
      · exact split_leaf_right_half_small_neg_im q χ hχ hq ρ hz hre0 hre1 hright himneg hsmall
      · exact split_leaf_right_half_mid_neg_im q χ hχ hq ρ hz hre0 hre1 hright himneg
          (not_lt.mp hsmall) himT
  · rcases le_or_gt ρ.re (1 / 2) with hleft | hright
    · exact split_leaf_left_half_pos_im q χ hχ hq ρ hz hre0 hre1 hleft himpos himT
    · by_cases hsmall : |ρ.im| < (1 / 20 : ℝ) / Real.log q
      · exact split_leaf_right_half_small_pos_im q χ hχ hq ρ hz hre0 hre1 hright himpos hsmall
      · exact split_leaf_right_half_mid_pos_im q χ hχ hq ρ hz hre0 hre1 hright himpos
          (not_lt.mp hsmall) himT

end LeanLab.HelfgottMajor.DecompF10073
