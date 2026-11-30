import Mathlib

/-!
# Split of `norm_main_part_grid_ge` (`HelfgottMajor/SPLIT_norm_main_part_ge`)

The parent leaf says the ten term main part
`M(u) = (u - 1) ∑_{n ≤ 10} n^{-u} + 10^{1-u}` has norm at least `11/10` at the ten grid points
`1 + k/20 ± 3i/2`, `k ≤ 4`.

The cut uses conjugation symmetry: `n^{conj u} = conj (n^u)` for natural `n`, so
`M(conj u) = conj M(u)` and `‖M(conj u)‖ = ‖M(u)‖`.  The five points with `Im u = -3/2` follow
from the five with `Im u = 3/2`, which are left as five LEAF evaluations.

The parent module has an unbuilt import chain, so this file imports Mathlib only and copies the
parent statement verbatim in the twin `norm_main_part_grid_ge_of_leaves`.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.B1129S3_grid

open Real Complex

/-- Conjugation symmetry of a natural number to a complex power: `n^{conj s} = conj (n^s)`,
from `Complex.cpow_conj` since `arg n = 0 ≠ π`.  Proved. -/
theorem natCast_cpow_conj (n : ℕ) (s : ℂ) :
    (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ ((n : ℂ) ^ s) := by
  rw [cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_pos.ne)]
  simp

/-- Conjugation symmetry of the main part: `M(conj u) = conj M(u)`.  Proved. -/
theorem main_part_conj (u : ℂ) :
    (starRingEnd ℂ u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (starRingEnd ℂ u)) +
        (10 : ℂ) ^ (1 - starRingEnd ℂ u) =
      starRingEnd ℂ ((u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) +
        (10 : ℂ) ^ (1 - u)) := by
  have h10 : (10 : ℂ) ^ (1 - starRingEnd ℂ u) = starRingEnd ℂ ((10 : ℂ) ^ (1 - u)) := by
    have := natCast_cpow_conj 10 (1 - u)
    simpa using this
  simp only [map_add, map_mul, map_sub, map_one, map_sum, map_div₀, natCast_cpow_conj, h10]

/-- The norm of the main part at `x - iy` equals its norm at `x + iy`, by `main_part_conj`.
Proved. -/
theorem norm_main_part_neg (x y : ℝ) :
    ‖((x : ℂ) + ((-y : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ ((x : ℂ) + ((-y : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - ((x : ℂ) + ((-y : ℝ) : ℂ) * I))‖ =
    ‖((x : ℂ) + (y : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)) +
      (10 : ℂ) ^ (1 - ((x : ℂ) + (y : ℂ) * I))‖ := by
  have hc : (x : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((x : ℂ) + (y : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hc, main_part_conj, Complex.norm_conj]

/-- If the sum of the real and imaginary parts of `z` is at least `8/5`, then `‖z‖ ≥ 11/10`.
This is the diagonal direction used for the five explicit grid evaluations. -/
theorem norm_ge_of_re_add_im_ge {z : ℂ} (h : 8 / 5 ≤ z.re + z.im) :
    11 / 10 ≤ ‖z‖ := by
  have hs : (11 / 10 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re - z.im)]
  nlinarith [norm_nonneg z]

/-- LEAF: the main part at the grid point `1 + 3i/2`, `k = 0`, one of the ten finite
evaluations of `norm_main_part_grid_ge` in the grid step of `norm_main_part_ge`; a sum of ten
complex powers `n^{-u}` evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.
mpmath at 30 digits gives `‖M‖ = 1.14790559`.  MEDIUM. -/
theorem norm_main_part_grid_ge_pos_0 :
    11 / 10 ≤ ‖((1 + ((0 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((0 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((0 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  apply norm_ge_of_re_add_im_ge
  norm_num [Finset.sum_Icc_succ_top]
  trace_state
  sorry

/-- LEAF: the main part at the grid point `1 + 1/20 + 3i/2`, `k = 1`, one of the ten finite
evaluations of `norm_main_part_grid_ge` in the grid step of `norm_main_part_ge`; a sum of ten
complex powers evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.
mpmath at 30 digits gives `‖M‖ = 1.18387084`.  MEDIUM. -/
theorem norm_main_part_grid_ge_pos_1 :
    11 / 10 ≤ ‖((1 + ((1 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((1 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((1 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  sorry

/-- LEAF: the main part at the grid point `1 + 2/20 + 3i/2`, `k = 2`, one of the ten finite
evaluations of `norm_main_part_grid_ge` in the grid step of `norm_main_part_ge`; a sum of ten
complex powers evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.
mpmath at 30 digits gives `‖M‖ = 1.21949793`.  MEDIUM. -/
theorem norm_main_part_grid_ge_pos_2 :
    11 / 10 ≤ ‖((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  sorry

/-- LEAF: the main part at the grid point `1 + 3/20 + 3i/2`, `k = 3`, one of the ten finite
evaluations of `norm_main_part_grid_ge` in the grid step of `norm_main_part_ge`; a sum of ten
complex powers evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.
mpmath at 30 digits gives `‖M‖ = 1.25485406`.  MEDIUM. -/
theorem norm_main_part_grid_ge_pos_3 :
    11 / 10 ≤ ‖((1 + ((3 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((3 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((3 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  sorry

/-- LEAF: the main part at the grid point `1 + 4/20 + 3i/2`, `k = 4`, one of the ten finite
evaluations of `norm_main_part_grid_ge` in the grid step of `norm_main_part_ge`; a sum of ten
complex powers evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.
mpmath at 30 digits gives `‖M‖ = 1.28999937`.  MEDIUM. -/
theorem norm_main_part_grid_ge_pos_4 :
    11 / 10 ≤ ‖((1 + ((4 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((4 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((4 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  sorry

/-- The parent leaf `SplitMainPartGrid.norm_main_part_grid_ge`, verbatim, from the five LEAF
evaluations at `Im u = 3/2` and the conjugation symmetry `norm_main_part_neg`. -/
theorem norm_main_part_grid_ge_of_leaves (k : ℕ) (hk : k ≤ 4) (y : ℝ)
    (hy : y = 3 / 2 ∨ y = -(3 / 2)) :
    11 / 10 ≤ ‖((1 + (k : ℝ) / 20 : ℝ) + y * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + y * I)) +
      (10 : ℂ) ^ (1 - (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + y * I))‖ := by
  have hpos : 11 / 10 ≤ ‖((1 + (k : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
    interval_cases k
    · exact norm_main_part_grid_ge_pos_0
    · exact norm_main_part_grid_ge_pos_1
    · exact norm_main_part_grid_ge_pos_2
    · exact norm_main_part_grid_ge_pos_3
    · exact norm_main_part_grid_ge_pos_4
  rcases hy with rfl | rfl
  · exact hpos
  · rw [norm_main_part_neg (1 + (k : ℝ) / 20) (3 / 2)]
    exact hpos

end LeanLab.HelfgottMajor.B1129S3_grid
