import Mathlib

/-!
# Split of `norm_main_part_sub_le` (`HelfgottMajor/SPLIT_norm_main_part_ge`)

The parent leaf says the ten term main part
`M(u) = (u - 1) ∑_{n ≤ 10} n^{-u} + 10^{1-u}` is `2`-Lipschitz on each horizontal piece
`1 ≤ Re u ≤ 6/5`, `Im u = ± 3/2`.

The cut:
* conjugation symmetry `M(conj u) = conj M(u)` reduces `Im u = -3/2` to `Im u = 3/2`;
* `HasDerivAt M (M' u) u` with `M'(u) = ∑_{n ≤ 10} (1 - (u - 1) log n) / n^u - 10^{1-u} log 10`,
  proved, and the mean value inequality on the convex piece reduce the parent to `‖M'‖ ≤ 2`;
* `‖M'‖ ≤ 2` on the piece follows from `‖M'‖ ≤ 9/10` at the five grid points
  `1 + k/20 + 3i/2`, a LEAF with mpmath maximum `0.7403`, and a `44`-Lipschitz bound on `M'`
  along the piece, proved by the mean value inequality from `HasDerivAt M' (M'' u) u`, proved,
  and the LEAF `‖M''‖ ≤ 44`, whose crude triangle bound is `34.83`; every point is within `1/40`
  of a grid point and `9/10 + 44/40 = 2`.

The parent module has an unbuilt import chain, so this file imports Mathlib only and copies the
parent statement verbatim in the twin `norm_main_part_sub_le_of_leaves`.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.B1129S3_sub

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

/-- Derivative of `u ↦ 1 / n^u` for `n ≥ 1`.  Proved. -/
theorem hasDerivAt_one_div_natCast_cpow (n : ℕ) (hn : 1 ≤ n) (u : ℂ) :
    HasDerivAt (fun u : ℂ => 1 / (n : ℂ) ^ u) (-(Complex.log n) / (n : ℂ) ^ u) u := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hne : (n : ℂ) ^ u ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  have h1 : HasDerivAt (fun u : ℂ => (n : ℂ) ^ u) ((n : ℂ) ^ u * Complex.log n * 1) u :=
    (hasDerivAt_id' u).const_cpow (Or.inl hn0)
  have h2 := (hasDerivAt_const u (1 : ℂ)).div h1 hne
  convert h2 using 1
  field_simp
  ring

/-- Derivative of the main part, `M'(u) = ∑_{n ≤ 10} (1 - (u - 1) log n) / n^u -
10^{1-u} log 10`, the derivative formula of `norm_main_part_sub_le`.  Proved. -/
theorem hasDerivAt_main_part (u : ℂ) :
    HasDerivAt (fun u : ℂ => (u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) +
        (10 : ℂ) ^ (1 - u))
      ((∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (u - 1) * Complex.log n) / (n : ℂ) ^ u) -
        (10 : ℂ) ^ (1 - u) * Complex.log 10) u := by
  have hs : HasDerivAt (fun u : ℂ => ∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u)
      (∑ n ∈ Finset.Icc (1 : ℕ) 10, -(Complex.log n) / (n : ℂ) ^ u) u := by
    apply HasDerivAt.fun_sum
    intro n hn
    exact hasDerivAt_one_div_natCast_cpow n (Finset.mem_Icc.mp hn).1 u
  have hl : HasDerivAt (fun u : ℂ => u - 1) 1 u := (hasDerivAt_id' u).sub_const 1
  have h10 : HasDerivAt (fun u : ℂ => (10 : ℂ) ^ (1 - u)) ((10 : ℂ) ^ (1 - u) *
      Complex.log 10 * (-1)) u :=
    ((hasDerivAt_id' u).const_sub 1).const_cpow (Or.inl (by norm_num))
  have h := (hl.mul hs).add h10
  convert h using 1
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have : ∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (u - 1) * Complex.log n) / (n : ℂ) ^ u =
      ∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 / (n : ℂ) ^ u + (u - 1) * (-(Complex.log n) / (n : ℂ) ^ u)) :=
    Finset.sum_congr rfl (fun n _ => by ring)
  rw [this]
  ring

/-- Every `x ∈ [1, 6/5]` is within `1/40` of a grid point `1 + k/20`, `k ≤ 4`.  Proved. -/
theorem exists_grid_near {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 6 / 5) :
    ∃ k : ℕ, k ≤ 4 ∧ |x - (1 + (k : ℝ) / 20)| ≤ 1 / 40 := by
  set t := (x - 1) * 20 + 1 / 2 with ht
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith
  refine ⟨⌊t⌋₊, ?_, ?_⟩
  · have : ⌊t⌋₊ < 5 := by
      rw [Nat.floor_lt ht0]; push_cast; rw [ht]; linarith
    omega
  · have hf1 := Nat.floor_le ht0
    have hf2 := Nat.lt_floor_add_one t
    rw [abs_le]
    constructor <;> nlinarith

/-- LEAF: the derivative `M'` at the five grid points `1 + k/20 + 3i/2`, `k ≤ 4`, the finite
evaluation step of the grid plus Lipschitz bound for `‖M'‖` inside the mean value step of
`norm_main_part_sub_le`; ten complex powers evaluated with explicit `exp`, `cos`, `sin`, `log`
bounds.  mpmath at 30 digits gives `0.74034, 0.73751, 0.73589, 0.73524, 0.73537`, all below
`9/10`.  MEDIUM. -/
theorem deriv_main_part_grid_le (k : ℕ) (hk : k ≤ 4) (z : ℂ)
    (hz : z = ((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  sorry

/-- Derivative of one term of `M'`: `u ↦ (1 - (u - 1) log n) / n^u` has derivative
`((u - 1) log² n - 2 log n) / n^u`, for `n ≥ 1`.  Proved. -/
theorem hasDerivAt_deriv_term (n : ℕ) (hn : 1 ≤ n) (u : ℂ) :
    HasDerivAt (fun u : ℂ => (1 - (u - 1) * Complex.log n) / (n : ℂ) ^ u)
      (((u - 1) * Complex.log n ^ 2 - 2 * Complex.log n) / (n : ℂ) ^ u) u := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hne : (n : ℂ) ^ u ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  have h1 : HasDerivAt (fun u : ℂ => (n : ℂ) ^ u) ((n : ℂ) ^ u * Complex.log n * 1) u :=
    (hasDerivAt_id' u).const_cpow (Or.inl hn0)
  have hnum : HasDerivAt (fun u : ℂ => 1 - (u - 1) * Complex.log n) (-(1 * Complex.log n)) u :=
    (((hasDerivAt_id' u).sub_const 1).mul_const (Complex.log n)).const_sub 1
  have h2 := hnum.div h1 hne
  convert h2 using 1
  field_simp
  ring

/-- Second derivative of the main part:
`M''(u) = ∑_{n ≤ 10} ((u - 1) log² n - 2 log n) / n^u + 10^{1-u} log² 10`.  Proved. -/
theorem hasDerivAt_deriv_main_part (u : ℂ) :
    HasDerivAt (fun u : ℂ => (∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (u - 1) * Complex.log n) /
        (n : ℂ) ^ u) - (10 : ℂ) ^ (1 - u) * Complex.log 10)
      ((∑ n ∈ Finset.Icc (1 : ℕ) 10, ((u - 1) * Complex.log n ^ 2 - 2 * Complex.log n) /
        (n : ℂ) ^ u) + (10 : ℂ) ^ (1 - u) * Complex.log 10 ^ 2) u := by
  have hs : HasDerivAt (fun u : ℂ => ∑ n ∈ Finset.Icc (1 : ℕ) 10,
      (1 - (u - 1) * Complex.log n) / (n : ℂ) ^ u)
      (∑ n ∈ Finset.Icc (1 : ℕ) 10, ((u - 1) * Complex.log n ^ 2 - 2 * Complex.log n) /
        (n : ℂ) ^ u) u := by
    apply HasDerivAt.fun_sum
    intro n hn
    exact hasDerivAt_deriv_term n (Finset.mem_Icc.mp hn).1 u
  have h10 : HasDerivAt (fun u : ℂ => (10 : ℂ) ^ (1 - u)) ((10 : ℂ) ^ (1 - u) *
      Complex.log 10 * (-1)) u :=
    ((hasDerivAt_id' u).const_sub 1).const_cpow (Or.inl (by norm_num))
  have h := hs.sub (h10.mul_const (Complex.log 10))
  convert h using 1
  ring

/-- `log 10 < 5/2`, from `log 10 = 3 log 2 + log (5/4)`, `log 2 < 0.6931471808` and
`log x ≤ x - 1`.  Proved. -/
theorem log_ten_lt : Real.log 10 < 5 / 2 := by
  have h : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  push_cast
  linarith

/-- One term of `M''`: for `1 ≤ n ≤ 10`, `1 ≤ Re z` and `‖z - 1‖ ≤ 2`,
`‖((z - 1) log² n - 2 log n) / n^z‖ ≤ 7 log n / n`.  Proved. -/
theorem norm_deriv2_term_le (n : ℕ) (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (z : ℂ) (h1 : 1 ≤ z.re)
    (hz1 : ‖z - 1‖ ≤ 2) :
    ‖((z - 1) * Complex.log n ^ 2 - 2 * Complex.log n) / (n : ℂ) ^ z‖ ≤
      7 * Real.log n / n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn10R : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hL1 : Real.log n ≤ 5 / 2 :=
    (Real.log_le_log (by linarith) hn10R).trans log_ten_lt.le
  rw [← Complex.natCast_log, norm_div, norm_natCast_cpow_of_pos (by omega)]
  have hden : (n : ℝ) ≤ (n : ℝ) ^ z.re := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ z.re := Real.rpow_le_rpow_of_exponent_le hnR h1
  have hnum : ‖(z - 1) * (Real.log n : ℂ) ^ 2 - 2 * (Real.log n : ℂ)‖ ≤ 7 * Real.log n := by
    calc ‖(z - 1) * (Real.log n : ℂ) ^ 2 - 2 * (Real.log n : ℂ)‖
        ≤ ‖(z - 1) * (Real.log n : ℂ) ^ 2‖ + ‖2 * (Real.log n : ℂ)‖ := norm_sub_le _ _
      _ = ‖z - 1‖ * Real.log n ^ 2 + 2 * Real.log n := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hL0]
          norm_num
      _ ≤ 2 * Real.log n ^ 2 + 2 * Real.log n := by
          have := mul_le_mul_of_nonneg_right hz1 (sq_nonneg (Real.log n))
          linarith
      _ ≤ 7 * Real.log n := by nlinarith
  have hnpos : (0 : ℝ) < n := by linarith
  calc ‖(z - 1) * (Real.log n : ℂ) ^ 2 - 2 * (Real.log n : ℂ)‖ / (n : ℝ) ^ z.re
      ≤ 7 * Real.log n / (n : ℝ) ^ z.re := by
        apply div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 7 * Real.log n / n := by
        apply div_le_div_of_nonneg_left (by linarith) hnpos hden

/-- `∑_{n ≤ 10} 7 log n / n ≤ 34`, using `log 1 = 0` and `log n ≤ log 10 < 5/2`; the true value
is `18.85`, the crude bound `33.76`.  Proved. -/
theorem sum_seven_log_div_le : ∑ n ∈ Finset.Icc (1 : ℕ) 10, 7 * Real.log n / n ≤ 34 := by
  have hb : ∀ k : ℕ, 2 ≤ k → k ≤ 10 → Real.log k ≤ 5 / 2 := fun k hk2 hk10 =>
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk10)).trans
      log_ten_lt.le
  have e : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [e]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  push_cast
  rw [Real.log_one]
  have b2 := hb 2 (by norm_num) (by norm_num)
  have b3 := hb 3 (by norm_num) (by norm_num)
  have b4 := hb 4 (by norm_num) (by norm_num)
  have b5 := hb 5 (by norm_num) (by norm_num)
  have b6 := hb 6 (by norm_num) (by norm_num)
  have b7 := hb 7 (by norm_num) (by norm_num)
  have b8 := hb 8 (by norm_num) (by norm_num)
  have b9 := hb 9 (by norm_num) (by norm_num)
  have b10 := hb 10 (by norm_num) (by norm_num)
  push_cast at b2 b3 b4 b5 b6 b7 b8 b9 b10
  linarith

/-- LEAF: `‖M''‖ ≤ 44` on the piece `1 ≤ Re u ≤ 6/5`, `Im u = 3/2`, the derivative bound of the
grid plus Lipschitz step for `‖M'‖` inside the mean value step of `norm_main_part_sub_le`;
the triangle bound with `log 1 = 0`, `0 ≤ log n ≤ log 10 < 2.31`, `‖n^{-u}‖ = n^{-Re u} ≤ 1/n`,
`‖10^{1-u}‖ ≤ 1`, `‖u - 1‖ ≤ 2` gives
`∑_{2 ≤ n ≤ 10} (2 · 2.31² + 2 · 2.31) / n + 2.31² = 34.83`; with exact logs and
`‖u - 1‖ ≤ 1.5133` it is `17.23`; mpmath gives `max ‖M''‖ = 0.5539` on the piece.  EASY. -/
theorem deriv2_main_part_le (z : ℂ) (h1 : 1 ≤ z.re) (h2 : z.re ≤ 6 / 5) (hz : z.im = 3 / 2) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, ((z - 1) * Complex.log n ^ 2 - 2 * Complex.log n) /
        (n : ℂ) ^ z) + (10 : ℂ) ^ (1 - z) * Complex.log 10 ^ 2‖ ≤ 44 := by
  have hz1 : ‖z - 1‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hz]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)]
    linarith
  have hsum : ‖∑ n ∈ Finset.Icc (1 : ℕ) 10, ((z - 1) * Complex.log n ^ 2 -
      2 * Complex.log n) / (n : ℂ) ^ z‖ ≤ 34 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans
      sum_seven_log_div_le)
    obtain ⟨hn1, hn10⟩ := Finset.mem_Icc.mp hn
    exact norm_deriv2_term_le n hn1 hn10 z h1 hz1
  have h10 : ‖(10 : ℂ) ^ (1 - z) * Complex.log 10 ^ 2‖ ≤ 25 / 4 := by
    have e10 : (10 : ℂ) = ((10 : ℝ) : ℂ) := by norm_num
    have hl : Complex.log 10 = ((Real.log 10 : ℝ) : ℂ) := by
      rw [e10, Complex.ofReal_log (by norm_num)]
    rw [norm_mul, norm_pow, hl, Complex.norm_real, Real.norm_eq_abs, e10,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hp : (10 : ℝ) ^ (1 - z).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
    have hl0 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have hsq : |Real.log 10| ^ 2 ≤ 25 / 4 := by
      rw [abs_of_nonneg hl0]; nlinarith [log_ten_lt]
    have hp0 : 0 ≤ (10 : ℝ) ^ (1 - z).re := Real.rpow_nonneg (by norm_num) _
    nlinarith [sq_nonneg |Real.log 10|]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 34 + 25 / 4 := add_le_add hsum h10
    _ ≤ 44 := by norm_num

/-- The piece `1 ≤ Re u ≤ 6/5`, `Im u = 3/2` is convex.  Proved. -/
theorem convex_piece : Convex ℝ {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 6 / 5 ∧ z.im = 3 / 2} := by
  intro x hx y hy p q hp hq hpq
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left hx.1 hp
  have e2 := mul_le_mul_of_nonneg_left hy.1 hq
  have e3 := mul_le_mul_of_nonneg_left hx.2.1 hp
  have e4 := mul_le_mul_of_nonneg_left hy.2.1 hq
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [hx.2.2, hy.2.2]
  linear_combination (3 / 2 : ℝ) * hpq

/-- `M'` is `44`-Lipschitz on the piece `Im u = 3/2`, by the mean value inequality with
`hasDerivAt_deriv_main_part` and the LEAF `deriv2_main_part_le`.  Proved from leaves. -/
theorem deriv_main_part_sub_le (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6 / 5) (hb1 : 1 ≤ b.re)
    (hb2 : b.re ≤ 6 / 5) (ha : a.im = 3 / 2) (hb : b.im = 3 / 2) :
    ‖((∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (a - 1) * Complex.log n) / (n : ℂ) ^ a) -
        (10 : ℂ) ^ (1 - a) * Complex.log 10) -
      ((∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (b - 1) * Complex.log n) / (n : ℂ) ^ b) -
        (10 : ℂ) ^ (1 - b) * Complex.log 10)‖ ≤ 44 * ‖a - b‖ := by
  have hmv := convex_piece.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℂ => (∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (u - 1) * Complex.log n) /
        (n : ℂ) ^ u) - (10 : ℂ) ^ (1 - u) * Complex.log 10)
    (f' := fun u : ℂ => (∑ n ∈ Finset.Icc (1 : ℕ) 10,
        ((u - 1) * Complex.log n ^ 2 - 2 * Complex.log n) / (n : ℂ) ^ u) +
        (10 : ℂ) ^ (1 - u) * Complex.log 10 ^ 2)
    (C := 44) (fun x _ => (hasDerivAt_deriv_main_part x).hasDerivWithinAt)
    (fun x hx => deriv2_main_part_le x hx.1 hx.2.1 hx.2.2)
    (show b ∈ {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 6 / 5 ∧ z.im = 3 / 2} from ⟨hb1, hb2, hb⟩)
    (show a ∈ {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 6 / 5 ∧ z.im = 3 / 2} from ⟨ha1, ha2, ha⟩)
  exact hmv

/-- `‖M'‖ ≤ 2` on the piece `Im u = 3/2`, from the grid LEAF, value at most `9/10`, plus the
Lipschitz bound `44 · (1/40)`.  Proved from leaves. -/
theorem deriv_main_part_le (z : ℂ) (h1 : 1 ≤ z.re) (h2 : z.re ≤ 6 / 5) (hz : z.im = 3 / 2) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 2 := by
  obtain ⟨k, hk, hd⟩ := exists_grid_near h1 h2
  set v : ℂ := ((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I with hv
  have hvre : v.re = 1 + (k : ℝ) / 20 := by simp [hv]
  have hvim : v.im = 3 / 2 := by simp [hv]
  have hkr : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hG := deriv_main_part_grid_le k hk v hv
  have hL := deriv_main_part_sub_le z v h1 h2 (by rw [hvre]; linarith) (by rw [hvre]; linarith)
    hz hvim
  have hdist : ‖z - v‖ ≤ 1 / 40 := by
    have : z - v = ((z.re - (1 + (k : ℝ) / 20) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hv, hz]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hd
  have htri := norm_le_insert'
    ((∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10)
    ((∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (v - 1) * Complex.log n) / (n : ℂ) ^ v) -
        (10 : ℂ) ^ (1 - v) * Complex.log 10)
  linarith

/-- The parent at `Im u = 3/2`: the mean value inequality on the convex piece with
`hasDerivAt_main_part` and `deriv_main_part_le`.  Proved from leaves. -/
theorem norm_main_part_sub_le_pos (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6 / 5)
    (hb1 : 1 ≤ b.re) (hb2 : b.re ≤ 6 / 5) (ha : a.im = 3 / 2) (hb : b.im = 3 / 2) :
    ‖((a - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ a) + (10 : ℂ) ^ (1 - a)) -
      ((b - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ b) + (10 : ℂ) ^ (1 - b))‖ ≤
      2 * ‖a - b‖ := by
  set s : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 6 / 5 ∧ z.im = 3 / 2} with hs
  have hconv : Convex ℝ s := convex_piece
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℂ => (u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) +
        (10 : ℂ) ^ (1 - u))
    (f' := fun u : ℂ => (∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (u - 1) * Complex.log n) /
        (n : ℂ) ^ u) - (10 : ℂ) ^ (1 - u) * Complex.log 10)
    (C := 2) (fun x _ => (hasDerivAt_main_part x).hasDerivWithinAt)
    (fun x hx => deriv_main_part_le x hx.1 hx.2.1 hx.2.2)
    (show b ∈ s from ⟨hb1, hb2, hb⟩) (show a ∈ s from ⟨ha1, ha2, ha⟩)
  exact hmv

/-- The parent leaf `SplitMainPartGrid.norm_main_part_sub_le`, verbatim, from the positive
piece by conjugation symmetry. -/
theorem norm_main_part_sub_le_of_leaves (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6 / 5)
    (hb1 : 1 ≤ b.re) (hb2 : b.re ≤ 6 / 5) (him : a.im = b.im)
    (hy : a.im = 3 / 2 ∨ a.im = -(3 / 2)) :
    ‖((a - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ a) + (10 : ℂ) ^ (1 - a)) -
      ((b - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ b) + (10 : ℂ) ^ (1 - b))‖ ≤
      2 * ‖a - b‖ := by
  rcases hy with hy | hy
  · exact norm_main_part_sub_le_pos a b ha1 ha2 hb1 hb2 hy (him ▸ hy)
  · have key := norm_main_part_sub_le_pos (starRingEnd ℂ a) (starRingEnd ℂ b)
      (by simpa using ha1) (by simpa using ha2) (by simpa using hb1) (by simpa using hb2)
      (by simp [hy]) (by simp [← him, hy])
    have ea := main_part_conj (starRingEnd ℂ a)
    have eb := main_part_conj (starRingEnd ℂ b)
    simp only [Complex.conj_conj] at ea eb
    have hab : ‖starRingEnd ℂ a - starRingEnd ℂ b‖ = ‖a - b‖ := by
      rw [← map_sub (starRingEnd ℂ) a b, Complex.norm_conj]
    rw [ea, eb, ← map_sub (starRingEnd ℂ), Complex.norm_conj]
    linarith

end LeanLab.HelfgottMajor.B1129S3_sub
