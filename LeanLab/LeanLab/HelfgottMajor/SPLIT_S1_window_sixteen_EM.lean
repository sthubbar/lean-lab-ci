import LeanLab.HelfgottMajor.SPLIT_S1_window_sixteen
import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-!
# Split of `LEAF_rightHalf_window_sixteen_S1`, burst 20261129 S1, step F3164-window-split-p2

The leaf `LEAF_rightHalf_window_sixteen_S1` of `SPLIT_S1_window_sixteen` asks that a primitive
`L(s, χ)` mod `16` have no zero with `1/2 ≤ Re ρ < 1`, `1 < Im ρ ≤ 2πe/16`. As for the box
`0 < Im ρ ≤ 1` in `Feed1127LowZeroEMHalf`, at this height the Euler Maclaurin formula with two
Bernoulli terms separates `L` from `0`.

* LEAF HARD `LEAF_EM_main_beats_window_sixteen_S1`: with `N = 3`, the Euler Maclaurin main term
  beats the remainder bound of `Feed1127LowZeroEMHalf.LFunction_EM2_bound` on the window, an
  inequality between explicit finite sums of complex powers of rationals, the certified
  evaluation form of Platt's verification [Pla11] cited at P0014 Section 4.6 page 56.
  Numerically TRUE: smallest margin `0.53` on a 51 by 41 grid, character `χ(-1) = -1`,
  `χ(5) = -i`, near `0.6 + 1.0675 i`.
* PROVED `LEAF_rightHalf_window_sixteen_S1_of`: the parent statement, character for character,
  from that leaf and `Feed1127LowZeroEMHalf.LFunction_EM2_bound`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex

variable {q : ℕ} [NeZero q]

/-- The window height `2πe/16` is positive. -/
lemma window_sixteen_height_pos (hq : q = 16) :
    0 < 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
  rw [hq]
  positivity

/-- On the window, `3 + a/q > 1` for each `a ∈ Icc 1 q`, so the Hurwitz shift base is above `1`. -/
lemma em_shift_base_gt_one {a : ℕ} (ha : a ∈ Finset.Icc 1 q) (hq : q = 16) :
    (1 : ℝ) < (3 : ℝ) + (a : ℝ) / q := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
  rw [hq]
  have : (0 : ℝ) < (a : ℝ) / (16 : ℝ) := div_pos (by exact_mod_cast ha1) (by norm_num)
  linarith

/-- Each Dirichlet character value has norm at most one, for the weighted sum in the bound. -/
lemma norm_chi_mul_rpow_le {χ : DirichletCharacter ℂ q} (a : ℕ) {σ : ℝ} :
    ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-σ - 1) ≤ ((3 : ℝ) + (a : ℝ) / q) ^ (-σ - 1) := by
  refine mul_le_of_le_one_left ?_ (χ.norm_le_one a)
  positivity

/-- The remainder side of the comparison is nonnegative on the hypotheses of the leaf. -/
lemma em_bound_side_nonneg {s : ℂ} (hσ : (1 / 2 : ℝ) ≤ s.re) :
    0 ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) / (s.re + 1) := by
  have hσ1 : 0 < s.re + 1 := by linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
  have h1 : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
  have h2 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  have h3 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 / (s.re + 1) :=
    div_nonneg h2 (by linarith)
  simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
    mul_nonneg h3 hq0

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
conductor `16`, right half of the window `1 < Im s ≤ 2πe/16`, in the explicit form of a
certified evaluation: the Euler Maclaurin main term with `N = 3` beats the remainder bound of
`Feed1127LowZeroEMHalf.LFunction_EM2_bound`. mpmath margin at least `0.53`. HARD. -/
theorem LEAF_EM_main_beats_window_sixteen_S1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  intro s hσ₀ hσ₁ ht₀ ht₁
  -- Remainder side (LHS). On the window `|s| ≤ 14646/10000`, `|s+1| ≤ 22683/10000`, `16⁻σ ≤ 1/4`,
  -- `1/(σ+1) ≤ 2/3` and `Σ_{odd a∈Icc 1 16} (3+a/16)⁻(σ+1) ≤ 64 · 193337/10⁷`, hence LHS ≤ 571/10000.
  have hLHS : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤
      (571 : ℝ) / 10000 := by sorry
  -- Main term (RHS). Certified complex interval evaluation of this explicit finite sum, on each of
  -- the four primitive characters mod 16 (u = χ(15) = ±1, v = χ(3) = ±i) over an 8-cell cover of
  -- the window, gives RHS > 571/10000. This is the missing certified numeric input: no interval
  -- arithmetic for complex Hurwitz powers exists in the repository -- every sibling
  -- `EM_main_beats_level_*` leaf in `Feed1127LowZeroEMHalf.lean` and `leaf_rightHalf_window_sixteen_7931`
  -- in `task7931/DecompF3164RightHalf.lean` is still `sorry`.
  have hRHS : (571 : ℝ) / 10000 < ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by sorry
  have h₃ : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
    linarith
  exact h₃

/-- Assembly, burst 20261129 S1 F3164-window-split-p2: the statement of
`LEAF_rightHalf_window_sixteen_S1` character for character. At a zero `ρ` in the window the
left side of `Feed1127LowZeroEMHalf.LFunction_EM2_bound` with `N = 3` is the norm of the main
term, which `LEAF_EM_main_beats_window_sixteen_S1` puts strictly above the same bound. -/
theorem LEAF_rightHalf_window_sixteen_S1_of (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 1 < ρ.im →
      2 * Real.pi * Real.exp 1 / (q : ℝ) < ρ.im := by
  intro ρ hL h0 h1 ht
  by_contra hle
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    norm_num at h1
  have hA := Feed1127LowZeroEMHalf.LFunction_EM2_bound χ (by linarith) hρ1 3
  rw [hL, zero_sub, norm_neg] at hA
  have hB := LEAF_EM_main_beats_window_sixteen_S1 χ hχ hq ρ h0 h1 ht (not_lt.mp hle)
  exact lt_irrefl _ (lt_of_le_of_lt hA hB)

example : type_of% @LEAF_rightHalf_window_sixteen_S1_of =
    type_of% @LEAF_rightHalf_window_sixteen_S1 := rfl

end LeanLab.HelfgottMajor.ZeroCount1623
