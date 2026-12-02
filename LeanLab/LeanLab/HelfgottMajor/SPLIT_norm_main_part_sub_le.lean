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

/-! ## Numerical core for the five grid leaves (work in progress, compiled)

All five leaves are TRUE (double precision): `‖S‖ = 0.740342, 0.737509, 0.735888,
0.735239, 0.735371` at `k = 0..4` against the target `9/10`, with
`Re = 0.6227, 0.6340, 0.6442, 0.6536, 0.6623` and `Im = 0.4005, 0.3768, 0.3556,
0.3366, 0.3196`, so `Re² + Im² ≤ 0.46 ≪ 81/100`.

Route: `n^{-z} = n^{-(1+c)} (cos (3/2 log n) - i sin (3/2 log n))` and
`10^{1-z} = 10^{-c}(cos (3/2 log 10) - i sin (3/2 log 10))`; each of the 55 terms is
compared with an explicit rational complex number via the product-perturbation bound
`norm_mul3_sub`, whose three factors are bounded by `ha_bound` (the `1 - (z-1) log n`
factor), `exp_neg_lip` + `exp_taylor16` (the modulus factor) and `phase_le` (the
oscillating factor).

The lemmas below compile (`tb_0_1` … `tb_0_10` are the ten per-term bounds of leaf `k=0`,
proved with explicit 6-place rational targets).  Still missing, for each `k`: the boundary
bound `bb_k` (careful: at `c = 0` the factor `Real.exp (-(0 * Real.log 10))` needs
`Real.exp_zero`) and the leaf assembly (split the `Finset.Icc 1 10` sum, telescope with
`norm_add_le`, close with `norm_num`). -/

private theorem I_pow_two_mul (N : ℕ) : Complex.I ^ (2 * N) = ((-1 : ℂ)) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, ih, pow_add, pow_one, Complex.I_sq]

private theorem I_pow_two_mul_add_one (N : ℕ) :
    Complex.I ^ (2 * N + 1) = ((-1 : ℂ)) ^ N * Complex.I := by
  rw [pow_add, I_pow_two_mul, pow_one]

private theorem taylor_split (x : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), (((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))
      = ((∑ j ∈ Finset.range N, (-1) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) : ℂ)
        + ((∑ j ∈ Finset.range N, (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) : ℂ)
          * Complex.I := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have he : ((x : ℂ) * Complex.I) ^ (2 * N) = (-1 : ℂ) ^ N * (x : ℂ) ^ (2 * N) := by
      rw [mul_pow, I_pow_two_mul]; ring
    have ho : ((x : ℂ) * Complex.I) ^ (2 * N + 1)
        = (-1 : ℂ) ^ N * (x : ℂ) ^ (2 * N + 1) * Complex.I := by
      rw [mul_pow, I_pow_two_mul_add_one]; ring
    rw [he, ho, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    ring

private theorem exp_bound_I (q : ℝ) (N : ℕ) (hN : 0 < N) (hq : |q| ≤ (N : ℝ)) :
    ‖Complex.exp ((q : ℂ) * Complex.I)
      - (((∑ j ∈ Finset.range N, (-1) ^ j * q ^ (2 * j) / ((2 * j).factorial : ℝ)) : ℂ)
        + ((∑ j ∈ Finset.range N, (-1) ^ j * q ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) : ℂ)
          * Complex.I)‖ ≤ |q| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 := by
  have hx : ‖((q : ℂ) * Complex.I)‖ / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      div_le_iff₀ (by positivity)]
    have h1 := abs_nonneg q
    push_cast
    linarith
  have hexp := Complex.exp_bound' (x := ((q : ℂ) * Complex.I)) (n := 2 * N) hx
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hexp
  rwa [taylor_split] at hexp



private theorem sum_cast_even (q : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((-1:ℂ)^j * (q:ℂ)^(2*j) / ((((2*j).factorial : ℝ)) : ℂ)))
      = (((∑ j ∈ Finset.range N, (-1:ℝ)^j * q^(2*j)/((2*j).factorial:ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem sum_cast_odd (q : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((-1:ℂ)^j * (q:ℂ)^(2*j+1) / ((((2*j+1).factorial : ℝ)) : ℂ)))
      = (((∑ j ∈ Finset.range N, (-1:ℝ)^j * q^(2*j+1)/((2*j+1).factorial:ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem re_diff_cos (q S1 S2 : ℝ) :
    (Complex.exp ((q : ℂ) * Complex.I) - (((S1 : ℝ) : ℂ) + ((S2 : ℝ) : ℂ) * Complex.I)).re
      = Real.cos q - S1 := by
  rw [show Complex.exp ((q : ℂ) * Complex.I)
      = ((Real.cos q : ℝ) : ℂ) + ((Real.sin q : ℝ) : ℂ) * Complex.I from Complex.exp_ofReal_mul_I q]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re,
    neg_zero, sub_zero, add_zero]

private theorem im_diff_sin (q S1 S2 : ℝ) :
    (Complex.exp ((q : ℂ) * Complex.I) - (((S1 : ℝ) : ℂ) + ((S2 : ℝ) : ℂ) * Complex.I)).im
      = Real.sin q - S2 := by
  rw [show Complex.exp ((q : ℂ) * Complex.I)
      = ((Real.cos q : ℝ) : ℂ) + ((Real.sin q : ℝ) : ℂ) * Complex.I from Complex.exp_ofReal_mul_I q]
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_im,
    neg_zero, sub_zero, add_zero]
  ring

private theorem cos_bound_gen (q : ℝ) (N : ℕ) (hN : 0 < N) (hq : |q| ≤ (N : ℝ)) :
    |Real.cos q - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * q ^ (2 * j) / ((2 * j).factorial : ℝ)|
      ≤ |q| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 := by
  have h := exp_bound_I q N hN hq
  rw [sum_cast_even q N, sum_cast_odd q N] at h
  have h2 : |(Complex.exp ((q : ℂ) * Complex.I)
      - ((((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * q ^ (2 * j) / ((2 * j).factorial : ℝ)) : ℝ) : ℂ)
        + (((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * q ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) : ℝ) : ℂ)
          * Complex.I)).re| ≤ |q| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 :=
    (Complex.abs_re_le_norm _).trans h
  rwa [re_diff_cos] at h2

private theorem sin_bound_gen (q : ℝ) (N : ℕ) (hN : 0 < N) (hq : |q| ≤ (N : ℝ)) :
    |Real.sin q - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * q ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)|
      ≤ |q| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 := by
  have h := exp_bound_I q N hN hq
  rw [sum_cast_even q N, sum_cast_odd q N] at h
  have h2 : |(Complex.exp ((q : ℂ) * Complex.I)
      - ((((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * q ^ (2 * j) / ((2 * j).factorial : ℝ)) : ℝ) : ℂ)
        + (((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * q ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) : ℝ) : ℂ)
          * Complex.I)).im| ≤ |q| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 :=
    (Complex.abs_im_le_norm _).trans h
  rwa [im_diff_sin] at h2

private theorem abs_exp_sub_exp_le {x y : ℝ} (hy : y ≤ 0) (hx : x ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have key : ‖Real.exp y - Real.exp x‖ ≤ (1:ℝ) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Set.Iic 0) (C := 1)
      (fun t _ => Real.differentiable_exp.differentiableAt)
      (fun t ht => by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
        exact Real.exp_le_one_iff.mpr ht)
      (convex_Iic (0:ℝ)) (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr hy)
  rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs] at key
  calc |Real.exp x - Real.exp y| = |Real.exp y - Real.exp x| := abs_sub_comm _ _
    _ ≤ |y - x| := key
    _ = |x - y| := abs_sub_comm _ _

/-- `exp (-(a*L))` is `a`-Lipschitz in `L` on `L ≥ 0`. -/
private theorem exp_neg_lip (a L Lh d : ℝ) (ha : 0 ≤ a) (hLn : 0 ≤ L) (hLh : 0 ≤ Lh) (hL : |L - Lh| ≤ d) :
    |Real.exp (-(a * L)) - Real.exp (-(a * Lh))| ≤ a * d := by
  have hy : -(a * Lh) ≤ 0 := by nlinarith
  have hx : -(a * L) ≤ 0 := by nlinarith
  have key := abs_exp_sub_exp_le hy hx
  have h2 : |-(a * L) - -(a * Lh)| = a * |L - Lh| := by
    rw [show -(a * L) - -(a * Lh) = -(a * (L - Lh)) by ring, abs_neg, abs_mul, abs_of_nonneg ha]
  rw [h2] at key
  calc |Real.exp (-(a * L)) - Real.exp (-(a * Lh))| ≤ a * |L - Lh| := key
    _ ≤ a * d := mul_le_mul_of_nonneg_left hL ha

/-- Taylor bound for `exp y`, `y ≤ 0`, from the 16-term sum. -/
private theorem exp_taylor16 (y A : ℝ) (hy : y ≤ 0) (hyb : |y| ≤ 8)
    (hSA : |(∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))) - A| ≤ (1/1000000:ℝ)) :
    |Real.exp y - A| ≤ |y| ^ 16 / ((16 : ℕ).factorial : ℝ) * 2 + (1/1000000:ℝ) := by
  have hx : ‖((y : ℝ) : ℂ)‖ / ((16 + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by norm_num)]
    linarith
  have hexp := Complex.exp_bound' (x := ((y : ℝ) : ℂ)) (n := 16) hx
  rw [Complex.norm_real, Real.norm_eq_abs] at hexp
  have hcast : (∑ m ∈ Finset.range 16, (((y : ℝ) : ℂ) ^ m / ((m.factorial : ℂ))))
      = (((∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_exp] at hexp
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hexp
  have h2 : |y| ^ 16 / ((16 : ℕ).factorial : ℝ) * 2
      = ‖((y : ℝ) : ℂ)‖ ^ 16 / ((16 : ℕ).factorial : ℝ) * 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h2] at hexp
  have e1 : Real.exp y - A
      = (Real.exp y - (∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))))
        + ((∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))) - A) := by ring
  have e2 : |Real.exp y - A|
      ≤ |Real.exp y - (∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ)))|
        + |(∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))) - A| := by
    rw [e1]
    have := norm_add_le (Real.exp y - (∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))))
      ((∑ m ∈ Finset.range 16, y ^ m / ((m.factorial : ℝ))) - A)
    simpa [Real.norm_eq_abs] using this
  linarith [e2, hexp, hSA]

/-- `exp (-t*I) = cos t - sin t * I`. -/
private theorem exp_neg_I (t : ℝ) :
    Complex.exp (-t * Complex.I)
      = ((Real.cos t : ℝ) : ℂ) - ((Real.sin t : ℝ) : ℂ) * Complex.I := by
  have h : -t * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Two-term split for `exp (-t*I)`. -/
private theorem exp_sub_I_le (L Lh : ℝ) :
    ‖Complex.exp (-L * Complex.I) - Complex.exp (-Lh * Complex.I)‖
      ≤ |Real.cos L - Real.cos Lh| + |Real.sin L - Real.sin Lh| := by
  have hid : Complex.exp (-L * Complex.I) - Complex.exp (-Lh * Complex.I)
      = (((Real.cos L - Real.cos Lh : ℝ)) : ℂ)
        + (((-(Real.sin L) + Real.sin Lh : ℝ)) : ℂ) * Complex.I := by
    rw [exp_neg_I L, exp_neg_I Lh]; push_cast; ring
  rw [hid]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (↑(Real.cos L - Real.cos Lh) + ↑(-(Real.sin L) + Real.sin Lh) * Complex.I : ℂ).re
      = Real.cos L - Real.cos Lh := by
    simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero]
  have e2 : (↑(Real.cos L - Real.cos Lh) + ↑(-(Real.sin L) + Real.sin Lh) * Complex.I : ℂ).im
      = -(Real.sin L) + Real.sin Lh := by
    simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero]
    ring
  rw [e1, e2, show -(Real.sin L) + Real.sin Lh = -(Real.sin L - Real.sin Lh) by ring, abs_neg]

/-- Phase factor bound. -/
private theorem phase_le (L Lh Ce So R d : ℝ) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hL : |L - Lh| ≤ d) (hCe : |Real.cos Lh - Ce| ≤ R)
    (hSo : |Real.sin Lh + So| ≤ R) :
    ‖Complex.exp (-L * Complex.I) - (((Ce : ℝ) : ℂ) + ((So : ℝ) : ℂ) * Complex.I)‖
      ≤ 2 * R + 2 * d := by
  have h1 : ‖Complex.exp (-L * Complex.I) - Complex.exp (-Lh * Complex.I)‖ ≤ 2 * d := by
    refine (exp_sub_I_le L Lh).trans ?_
    have e1 := Real.abs_cos_sub_cos_le L Lh
    have e2 := Real.abs_sin_sub_sin_le L Lh
    linarith
  have h2 : ‖Complex.exp (-Lh * Complex.I) - (((Ce : ℝ) : ℂ) + ((So : ℝ) : ℂ) * Complex.I)‖
      ≤ 2 * R := by
    have hid : Complex.exp (-Lh * Complex.I) - (((Ce : ℝ) : ℂ) + ((So : ℝ) : ℂ) * Complex.I)
        = (((Real.cos Lh - Ce : ℝ)) : ℂ) + (((-(Real.sin Lh) - So : ℝ)) : ℂ) * Complex.I := by
      rw [exp_neg_I Lh]; push_cast; ring
    rw [hid]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (↑(Real.cos Lh - Ce) + ↑(-(Real.sin Lh) - So) * Complex.I : ℂ).re = Real.cos Lh - Ce := by
      simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero]
    have e2 : (↑(Real.cos Lh - Ce) + ↑(-(Real.sin Lh) - So) * Complex.I : ℂ).im = -(Real.sin Lh) - So := by
      simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero]
      ring
    rw [e1, e2, show -(Real.sin Lh) - So = -(Real.sin Lh + So) by ring, abs_neg]
    linarith
  calc ‖Complex.exp (-L * Complex.I) - (((Ce : ℝ) : ℂ) + ((So : ℝ) : ℂ) * Complex.I)‖
      = ‖(Complex.exp (-L * Complex.I) - Complex.exp (-Lh * Complex.I))
        + (Complex.exp (-Lh * Complex.I) - (((Ce : ℝ) : ℂ) + ((So : ℝ) : ℂ) * Complex.I))‖ := by
        congr 1; ring
    _ ≤ 2 * R + 2 * d := by
        have := norm_add_le (Complex.exp (-L * Complex.I) - Complex.exp (-Lh * Complex.I))
          (Complex.exp (-Lh * Complex.I) - (((Ce : ℝ) : ℂ) + ((So : ℝ) : ℂ) * Complex.I))
        linarith

/-- Perturbation of `1 - w*L`. -/
private theorem norm_exp_pure_I (t : ℝ) : ‖Complex.exp ((-t : ℝ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  norm_num

private theorem ha_bound (w : ℂ) (L Lh W d : ℝ) (hw : ‖w‖ ≤ W) (hL : |L - Lh| ≤ d) :
    ‖(1 - w * ((L : ℝ) : ℂ)) - (1 - w * ((Lh : ℝ) : ℂ))‖ ≤ W * d := by
  have hid : (1 - w * ((L : ℝ) : ℂ)) - (1 - w * ((Lh : ℝ) : ℂ)) = w * (((Lh - L : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |Lh - L| ≤ d := by rw [abs_sub_comm]; exact hL
  exact mul_le_mul hw h2 (abs_nonneg _) (le_trans (norm_nonneg w) hw)

/-- Generic product perturbation bound. -/
private theorem norm_mul3_sub (a a0 b b0 p p0 : ℂ) (α β pq M : ℝ)
    (hα : ‖a - a0‖ ≤ α) (hM : ‖a0‖ ≤ M) (hβ : ‖b - b0‖ ≤ β) (hπ : ‖p - p0‖ ≤ pq)
    (hp : ‖p‖ ≤ 1) (hbn : ‖b0‖ ≤ 1) :
    ‖a * b * p - a0 * b0 * p0‖ ≤ α * (‖b0‖ + β) + M * β + M * ‖b0‖ * pq := by
  have hid : a * b * p - a0 * b0 * p0
      = (a - a0) * b * p + a0 * (b - b0) * p + a0 * b0 * (p - p0) := by ring
  have hα0 : (0:ℝ) ≤ α := le_trans (norm_nonneg _) hα
  have hβ0 : (0:ℝ) ≤ β := le_trans (norm_nonneg _) hβ
  have hM0 : (0:ℝ) ≤ M := le_trans (norm_nonneg _) hM
  have hb0n : (0:ℝ) ≤ ‖b0‖ := norm_nonneg _
  have hb1 : ‖b‖ ≤ ‖b0‖ + β := by
    calc ‖b‖ = ‖(b - b0) + b0‖ := by rw [sub_add_cancel]
      _ ≤ ‖b - b0‖ + ‖b0‖ := norm_add_le _ _
      _ ≤ β + ‖b0‖ := add_le_add hβ le_rfl
      _ = ‖b0‖ + β := by ring
  have h1 : ‖(a - a0) * b * p‖ ≤ α * (‖b0‖ + β) := by
    rw [norm_mul, norm_mul]
    calc ‖a - a0‖ * ‖b‖ * ‖p‖ ≤ ‖a - a0‖ * ‖b‖ * 1 := by
          apply mul_le_mul_of_nonneg_left hp; positivity
      _ = ‖a - a0‖ * ‖b‖ := by ring
      _ ≤ α * (‖b0‖ + β) := mul_le_mul hα hb1 (norm_nonneg _) hα0
  have h2 : ‖a0 * (b - b0) * p‖ ≤ M * β := by
    rw [norm_mul, norm_mul]
    have s1 : ‖a0‖ * ‖b - b0‖ ≤ M * β := mul_le_mul hM hβ (norm_nonneg _) hM0
    calc ‖a0‖ * ‖b - b0‖ * ‖p‖ ≤ M * β * 1 := mul_le_mul s1 hp (norm_nonneg _) (by positivity)
      _ = M * β := by ring
  have h3 : ‖a0 * b0 * (p - p0)‖ ≤ M * ‖b0‖ * pq := by
    rw [norm_mul, norm_mul]
    have s1 : ‖a0‖ * ‖b0‖ ≤ M * ‖b0‖ := mul_le_mul_of_nonneg_right hM hb0n
    calc ‖a0‖ * ‖b0‖ * ‖p - p0‖ ≤ (M * ‖b0‖) * pq :=
          mul_le_mul s1 hπ (norm_nonneg _) (by positivity)
      _ = M * ‖b0‖ * pq := by ring
  rw [hid]
  have e1 : ‖(a - a0) * b * p + a0 * (b - b0) * p‖
      ≤ ‖(a - a0) * b * p‖ + ‖a0 * (b - b0) * p‖ := norm_add_le _ _
  have e2 : ‖(a - a0) * b * p + a0 * (b - b0) * p + a0 * b0 * (p - p0)‖
      ≤ ‖(a - a0) * b * p + a0 * (b - b0) * p‖ + ‖a0 * b0 * (p - p0)‖ := norm_add_le _ _
  linarith

/-- `log 1 = 0`. -/
private theorem log_1_bnd : |Real.log 1 - (0:ℝ)| ≤ (0:ℝ) := by
  rw [Real.log_one, sub_zero, abs_zero]

/-- `log 2`, six digits. -/
private theorem log_2_bnd : |Real.log 2 - (693147/1000000 : ℝ)| ≤ (1/1000000:ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [abs_le]
  constructor <;> linarith

/-- `log 3`, via the logarithmic series at `x = -1/2`. -/
private theorem log_3_bnd : |Real.log 3 - (1098612/1000000 : ℝ)| ≤ (1/100000:ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-(1/2) : ℝ)) (by norm_num) 20
  rw [show (1:ℝ) - (-(1/2)) = 3/2 by norm_num] at h
  rw [show |(-(1/2) : ℝ)| ^ (20 + 1) / (1 - |(-(1/2) : ℝ)|) = (1/1048576:ℝ) by norm_num] at h
  have hS : (∑ i ∈ Finset.range 20, (-(1/2) : ℝ) ^ (i + 1) / ((i:ℝ) + 1))
      = ((-8247859122731)/20341724282880 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hS] at h
  have hlog : |Real.log (3/2) - (8247859122731/20341724282880 : ℝ)| ≤ (1/1048576:ℝ) := by
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h3 : Real.log 3 = Real.log 2 + Real.log (3/2) := by
    have hh := Real.log_mul (x := (2:ℝ)) (y := (3/2)) (by norm_num) (by norm_num)
    rw [show (2:ℝ) * (3/2) = 3 by norm_num] at hh
    exact hh
  have h₂ := (abs_le.mp log_2_bnd)
  have h₃ := (abs_le.mp hlog)
  rw [h3, abs_le]
  constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]

/-- `log 5`, via the series at `x = -1/4`. -/
private theorem log_5_bnd : |Real.log 5 - (1609438/1000000 : ℝ)| ≤ (1/100000:ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-(1/4) : ℝ)) (by norm_num) 12
  rw [show (1:ℝ) - (-(1/4)) = 5/4 by norm_num] at h
  rw [show |(-(1/4) : ℝ)| ^ (12 + 1) / (1 - |(-(1/4) : ℝ)|) = (1/50331648:ℝ) by norm_num] at h
  have hS : (∑ i ∈ Finset.range 12, (-(1/4) : ℝ) ^ (i + 1) / ((i:ℝ) + 1))
      = ((-51888063757)/232532213760 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hS] at h
  have hlog : |Real.log (5/4) - (51888063757/232532213760 : ℝ)| ≤ (1/50331648:ℝ) := by
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h5 : Real.log 5 = Real.log 4 + Real.log (5/4) := by
    have hh := Real.log_mul (x := (4:ℝ)) (y := (5/4)) (by norm_num) (by norm_num)
    rw [show (4:ℝ) * (5/4) = 5 by norm_num] at hh
    exact hh
  have h2 := (abs_le.mp log_2_bnd)
  have h₅ := (abs_le.mp hlog)
  rw [show Real.log 4 = 2 * Real.log 2 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at h5
  rw [h5, abs_le]
  constructor <;> linarith [h2.1, h2.2, h₅.1, h₅.2]

/-- `log 7`, via `log 7 = 3 log 2 - log (8/7)`. -/
private theorem log_7_bnd : |Real.log 7 - (1945910/1000000 : ℝ)| ≤ (1/100000:ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-(1/7) : ℝ)) (by norm_num) 10
  rw [show (1:ℝ) - (-(1/7)) = 8/7 by norm_num] at h
  rw [show |(-(1/7) : ℝ)| ^ (10 + 1) / (1 - |(-(1/7) : ℝ)|) = (1/1694851494:ℝ) by norm_num] at h
  have hS : (∑ i ∈ Finset.range 10, (-(1/7) : ℝ) ^ (i + 1) / ((i:ℝ) + 1))
      = ((-13578952813)/101691089640 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hS] at h
  have hlog : |Real.log (8/7) - (13578952813/101691089640 : ℝ)| ≤ (1/1694851494:ℝ) := by
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h7 : Real.log 7 = Real.log 8 - Real.log (8/7) := by
    have hh := Real.log_div (x := (8:ℝ)) (y := (8/7)) (by norm_num) (by norm_num)
    rw [show (8:ℝ) / (8/7) = 7 by norm_num] at hh
    exact hh
  have h2 := (abs_le.mp log_2_bnd)
  have h₇ := (abs_le.mp hlog)
  rw [show Real.log 8 = 3 * Real.log 2 by
        rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num] at h7
  rw [h7, abs_le]
  constructor <;> linarith [h2.1, h2.2, h₇.1, h₇.2]

private theorem log_4_bnd : |Real.log 4 - (1386294/1000000 : ℝ)| ≤ (1/10000:ℝ) := by
  have h2 := (abs_le.mp log_2_bnd)
  rw [show Real.log 4 = 2 * Real.log 2 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

private theorem log_6_bnd : |Real.log 6 - (1791759/1000000 : ℝ)| ≤ (1/10000:ℝ) := by
  have h2 := (abs_le.mp log_2_bnd)
  have h3 := (abs_le.mp log_3_bnd)
  rw [show Real.log 6 = Real.log 2 + Real.log 3 by
        have hh := Real.log_mul (x := (2:ℝ)) (y := (3:ℝ)) (by norm_num) (by norm_num)
        rw [show (2:ℝ) * 3 = 6 by norm_num] at hh
        exact hh]
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

private theorem log_8_bnd : |Real.log 8 - (2079442/1000000 : ℝ)| ≤ (1/10000:ℝ) := by
  have h2 := (abs_le.mp log_2_bnd)
  rw [show Real.log 8 = 3 * Real.log 2 by
        rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num]
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

private theorem log_9_bnd : |Real.log 9 - (2197225/1000000 : ℝ)| ≤ (1/10000:ℝ) := by
  have h3 := (abs_le.mp log_3_bnd)
  rw [show Real.log 9 = 2 * Real.log 3 by
        rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num]
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

private theorem log_10_bnd : |Real.log 10 - (2302585/1000000 : ℝ)| ≤ (1/10000:ℝ) := by
  have h2 := (abs_le.mp log_2_bnd)
  have h5 := (abs_le.mp log_5_bnd)
  rw [show Real.log 10 = Real.log 2 + Real.log 5 by
        have hh := Real.log_mul (x := (2:ℝ)) (y := (5:ℝ)) (by norm_num) (by norm_num)
        rw [show (2:ℝ) * 5 = 10 by norm_num] at hh
        exact hh]
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h5.1, h5.2]


private theorem tb_0_1 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := by
  have hlog1 : Complex.log ((1:ℕ):ℂ) = 0 := by
    rw [← Complex.natCast_log]
    simp
  have hpow1 : ((1:ℕ):ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [hlog1, hpow1]
  norm_num

private theorem tb_0_2 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((11/1000000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 2 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 2 : ℝ)) : ℂ) + (((3/2) * Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 2 - ((693147/1000000 : ℝ))| ≤ (((1/1000000) : ℝ)) := log_2_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/10000000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 2) ((693147/1000000 : ℝ)) (17/10) (((1/1000000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) - ((((1/2) : ℝ) : ℝ) : ℂ)‖ ≤ (((45056000006114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 2) ((693147/1000000 : ℝ)) (((1/1000000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))) - (((1/2) : ℝ))| ≤ (((6114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((693147/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((693147/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((1/2) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))) (((1/2) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((693147/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((6114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 2)) - (((1/2) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 2)) - Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))) - (((1/2) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 2)) - (((1/2) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 2)) - Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))) - (((1/2) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 2)) - Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((693147/1000000 : ℝ)))) - (((1/2) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((693147/1000000 : ℝ))) - (((506461/1000000) : ℝ))| ≤ (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((693147/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((693147/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((693147/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((506461/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((693147/1000000 : ℝ))) - (((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((506461/1000000) : ℝ)))
    have he : Real.cos ((3/2) * ((693147/1000000 : ℝ))) - (((506461/1000000) : ℝ))
        = (Real.cos ((3/2) * ((693147/1000000 : ℝ))) - (((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((506461/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((693147/1000000 : ℝ))) + (((-862263/1000000) : ℝ))| ≤ (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((693147/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((693147/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((693147/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-862263/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((693147/1000000 : ℝ))) - (((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-862263/1000000) : ℝ)))
    have he : Real.sin ((3/2) * ((693147/1000000 : ℝ))) + (((-862263/1000000) : ℝ))
        = (Real.sin ((3/2) * ((693147/1000000 : ℝ))) - (((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-862263/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) - (((((506461/1000000) : ℝ) : ℝ) : ℂ) + ((((-862263/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 2) ((3/2) * ((693147/1000000 : ℝ))) (((506461/1000000) : ℝ)) (((-862263/1000000) : ℝ))
      ((((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/1000000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 2 - (3/2) * ((693147/1000000 : ℝ)) = (3/2) * (Real.log 2 - ((693147/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 2 : ℝ) : ℂ) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 2)
    rw [show ((↑(-((3/2) * Real.log 2)) : ℂ)) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((1/2) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/2) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 2)) : ℝ)) : ℂ))) (b0 := ((((1/2) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((506461/1000000) : ℝ) : ℝ) : ℂ) + ((((-862263/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/10000000) : ℝ)) (β := ((45056000006114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((4079441/2000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ) : ℝ) : ℂ)) * ((((1/2) : ℝ) : ℝ) : ℂ)
      * (((((506461/1000000) : ℝ) : ℝ) : ℂ) + ((((-862263/1000000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((1/2) : ℝ) : ℝ) : ℂ)‖ = (((1/2) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/2) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_3 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((1/15625) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((3 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 3 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 3 : ℝ)) : ℂ) + (((3/2) * Real.log 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 3 - ((1098612/1000000 : ℝ))| ≤ (((1/100000) : ℝ)) := log_3_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/1000000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 3) ((1098612/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) - ((((333333/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ (((36753179081031343671897329175263313797891589272429235622744791491652862096033831331346734249/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 3) ((1098612/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))) - (((333333/1000000) : ℝ))| ≤ (((1438209078046897329175263313797891589272429235622744791491652862096033831331346734249/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((1098612/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((1098612/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((333333/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))) (((333333/1000000) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((1098612/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((1438209078046897329175263313797891589272429235622744791491652862096033831331346734249/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 3)) - (((333333/1000000) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 3)) - Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))) - (((333333/1000000) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 3)) - (((333333/1000000) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 3)) - Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))) - (((333333/1000000) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 3)) - Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((1098612/1000000 : ℝ)))) - (((333333/1000000) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - (((-15409/200000) : ℝ))| ≤ (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((1098612/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1098612/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1098612/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-15409/200000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - (((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-15409/200000) : ℝ)))
    have he : Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - (((-15409/200000) : ℝ))
        = (Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - (((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-15409/200000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((1098612/1000000 : ℝ))) + (((-249257/250000) : ℝ))| ≤ (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((1098612/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1098612/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1098612/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-249257/250000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1098612/1000000 : ℝ))) - (((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-249257/250000) : ℝ)))
    have he : Real.sin ((3/2) * ((1098612/1000000 : ℝ))) + (((-249257/250000) : ℝ))
        = (Real.sin ((3/2) * ((1098612/1000000 : ℝ))) - (((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-249257/250000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) - (((((-15409/200000) : ℝ) : ℝ) : ℂ) + ((((-249257/250000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 3) ((3/2) * ((1098612/1000000 : ℝ))) (((-15409/200000) : ℝ)) (((-249257/250000) : ℝ))
      ((((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/100000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 3 - (3/2) * ((1098612/1000000 : ℝ)) = (3/2) * (Real.log 3 - ((1098612/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 3 : ℝ) : ℂ) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 3)
    rw [show ((↑(-((3/2) * Real.log 3)) : ℂ)) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((333333/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((333333/1000000) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 3)) : ℝ)) : ℂ))) (b0 := ((((333333/1000000) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-15409/200000) : ℝ) : ℝ) : ℂ) + ((((-249257/250000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/1000000) : ℝ)) (β := ((36753179081031343671897329175263313797891589272429235622744791491652862096033831331346734249/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((1323959/500000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ) : ℝ) : ℂ)) * ((((333333/1000000) : ℝ) : ℝ) : ℂ)
      * (((((-15409/200000) : ℝ) : ℝ) : ℂ) + ((((-249257/250000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((333333/1000000) : ℝ) : ℝ) : ℂ)‖ = (((333333/1000000) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((333333/1000000) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_4 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((587/1000000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 4 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 4 : ℝ)) : ℂ) + (((3/2) * Real.log 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 4 - ((1386294/1000000 : ℝ))| ≤ (((1/10000) : ℝ)) := log_4_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/100000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 4) ((1386294/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) - ((((1/4) : ℝ) : ℝ) : ℂ)‖ ≤ (((34718756114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 4) ((1386294/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))) - (((1/4) : ℝ))| ≤ (((6114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((1386294/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((1386294/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((1/4) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))) (((1/4) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((1386294/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((6114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 4)) - (((1/4) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 4)) - Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))) - (((1/4) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 4)) - (((1/4) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 4)) - Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))) - (((1/4) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 4)) - Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((1386294/1000000 : ℝ)))) - (((1/4) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - (((-243497/500000) : ℝ))| ≤ (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((1386294/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1386294/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1386294/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-243497/500000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - (((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-243497/500000) : ℝ)))
    have he : Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - (((-243497/500000) : ℝ))
        = (Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - (((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-243497/500000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((1386294/1000000 : ℝ))) + (((-174681/200000) : ℝ))| ≤ (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((1386294/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1386294/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1386294/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-174681/200000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1386294/1000000 : ℝ))) - (((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-174681/200000) : ℝ)))
    have he : Real.sin ((3/2) * ((1386294/1000000 : ℝ))) + (((-174681/200000) : ℝ))
        = (Real.sin ((3/2) * ((1386294/1000000 : ℝ))) - (((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-174681/200000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) - (((((-243497/500000) : ℝ) : ℝ) : ℂ) + ((((-174681/200000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 4) ((3/2) * ((1386294/1000000 : ℝ))) (((-243497/500000) : ℝ)) (((-174681/200000) : ℝ))
      ((((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/10000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 4 - (3/2) * ((1386294/1000000 : ℝ)) = (3/2) * (Real.log 4 - ((1386294/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 4 : ℝ) : ℂ) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 4)
    rw [show ((↑(-((3/2) * Real.log 4)) : ℂ)) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((1/4) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/4) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 4)) : ℝ)) : ℂ))) (b0 := ((((1/4) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-243497/500000) : ℝ) : ℝ) : ℂ) + ((((-174681/200000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/100000) : ℝ)) (β := ((34718756114185432500696886600704633246331139690887924540300637752605180106193271045095799176477/343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((3079441/1000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ) : ℝ) : ℂ)) * ((((1/4) : ℝ) : ℝ) : ℂ)
      * (((((-243497/500000) : ℝ) : ℝ) : ℂ) + ((((-174681/200000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((1/4) : ℝ) : ℝ) : ℂ)‖ = (((1/4) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/4) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_5 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((63/1000000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((5 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 5 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 5 : ℝ)) : ℂ) + (((3/2) * Real.log 5 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 5 - ((1609438/1000000 : ℝ))| ≤ (((1/100000) : ℝ)) := log_5_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/1000000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 5) ((1609438/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) - ((((1/5) : ℝ) : ℝ) : ℂ)‖ ≤ (((1755941331134572722403830417458614483100997877319357230125253248065487090695314942851305602947252481/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 5) ((1609438/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))) - (((1/5) : ℝ))| ≤ (((30924884572722403830417458614483100997877319357230125253248065487090695314942851305602947252481/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((1609438/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((1609438/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((1/5) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))) (((1/5) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((1609438/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((30924884572722403830417458614483100997877319357230125253248065487090695314942851305602947252481/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 5)) - (((1/5) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 5)) - Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))) - (((1/5) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 5)) - (((1/5) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 5)) - Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))) - (((1/5) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 5)) - Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((1609438/1000000 : ℝ)))) - (((1/5) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - (((-373441/500000) : ℝ))| ≤ (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((1609438/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1609438/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1609438/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-373441/500000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - (((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-373441/500000) : ℝ)))
    have he : Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - (((-373441/500000) : ℝ))
        = (Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - (((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-373441/500000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((1609438/1000000 : ℝ))) + (((-664957/1000000) : ℝ))| ≤ (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((1609438/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1609438/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1609438/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-664957/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1609438/1000000 : ℝ))) - (((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-664957/1000000) : ℝ)))
    have he : Real.sin ((3/2) * ((1609438/1000000 : ℝ))) + (((-664957/1000000) : ℝ))
        = (Real.sin ((3/2) * ((1609438/1000000 : ℝ))) - (((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-664957/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) - (((((-373441/500000) : ℝ) : ℝ) : ℂ) + ((((-664957/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 5) ((3/2) * ((1609438/1000000 : ℝ))) (((-373441/500000) : ℝ)) (((-664957/1000000) : ℝ))
      ((((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/100000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 5 - (3/2) * ((1609438/1000000 : ℝ)) = (3/2) * (Real.log 5 - ((1609438/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 5 : ℝ) : ℂ) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 5)
    rw [show ((↑(-((3/2) * Real.log 5)) : ℂ)) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((1/5) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/5) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 5)) : ℝ)) : ℂ))) (b0 := ((((1/5) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-373441/500000) : ℝ) : ℝ) : ℂ) + ((((-664957/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/1000000) : ℝ)) (β := ((1755941331134572722403830417458614483100997877319357230125253248065487090695314942851305602947252481/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((3414157/1000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ) : ℝ) : ℂ)) * ((((1/5) : ℝ) : ℝ) : ℂ)
      * (((((-373441/500000) : ℝ) : ℝ) : ℂ) + ((((-664957/1000000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((1/5) : ℝ) : ℝ) : ℂ)‖ = (((1/5) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/5) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_6 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((147/250000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((6 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 6 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 6 : ℝ)) : ℂ) + (((3/2) * Real.log 6 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 6 - ((1791759/1000000 : ℝ))| ≤ (((1/10000) : ℝ)) := log_6_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/100000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 6) ((1791759/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) - ((((166667/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ (((1449399415109960466494912090117607018603990663648492792991362362563703051075702599387873184984835636329/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 6) ((1791759/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))) - (((166667/1000000) : ℝ))| ≤ (((15479109960466494912090117607018603990663648492792991362362563703051075702599387873184984835636329/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((1791759/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((1791759/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((166667/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))) (((166667/1000000) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((1791759/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((15479109960466494912090117607018603990663648492792991362362563703051075702599387873184984835636329/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 6)) - (((166667/1000000) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 6)) - Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))) - (((166667/1000000) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 6)) - (((166667/1000000) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 6)) - Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))) - (((166667/1000000) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 6)) - Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((1791759/1000000 : ℝ)))) - (((166667/1000000) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - (((-5617/6250) : ℝ))| ≤ (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((1791759/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1791759/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1791759/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-5617/6250) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - (((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-5617/6250) : ℝ)))
    have he : Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - (((-5617/6250) : ℝ))
        = (Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - (((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-5617/6250) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((1791759/1000000 : ℝ))) + (((-438523/1000000) : ℝ))| ≤ (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((1791759/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1791759/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1791759/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-438523/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1791759/1000000 : ℝ))) - (((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-438523/1000000) : ℝ)))
    have he : Real.sin ((3/2) * ((1791759/1000000 : ℝ))) + (((-438523/1000000) : ℝ))
        = (Real.sin ((3/2) * ((1791759/1000000 : ℝ))) - (((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-438523/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) - (((((-5617/6250) : ℝ) : ℝ) : ℂ) + ((((-438523/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 6) ((3/2) * ((1791759/1000000 : ℝ))) (((-5617/6250) : ℝ)) (((-438523/1000000) : ℝ))
      ((((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/10000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 6 - (3/2) * ((1791759/1000000 : ℝ)) = (3/2) * (Real.log 6 - ((1791759/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 6 : ℝ) : ℂ) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 6)
    rw [show ((↑(-((3/2) * Real.log 6)) : ℂ)) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((166667/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((166667/1000000) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 6)) : ℝ)) : ℂ))) (b0 := ((((166667/1000000) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-5617/6250) : ℝ) : ℝ) : ℂ) + ((((-438523/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/100000) : ℝ)) (β := ((1449399415109960466494912090117607018603990663648492792991362362563703051075702599387873184984835636329/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((7375277/2000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ) : ℝ) : ℂ)) * ((((166667/1000000) : ℝ) : ℝ) : ℂ)
      * (((((-5617/6250) : ℝ) : ℝ) : ℂ) + ((((-438523/1000000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((166667/1000000) : ℝ) : ℝ) : ℂ)‖ = (((166667/1000000) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((166667/1000000) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_7 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((67/1000000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((7 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 7 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 7 : ℝ)) : ℂ) + (((3/2) * Real.log 7 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 7 - ((1945910/1000000 : ℝ))| ≤ (((1/100000) : ℝ)) := log_7_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/1000000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 7) ((1945910/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) - ((((142857/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ (((11511760774179578193311669902981110600051135587175745116783281948938920435176317980925441/1046139494400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 7) ((1945910/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))) - (((142857/1000000) : ℝ))| ≤ (((4226335779578193311669902981110600051135587175745116783281948938920435176317980925441/1046139494400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((1945910/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((1945910/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((142857/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))) (((142857/1000000) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((1945910/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((4226335779578193311669902981110600051135587175745116783281948938920435176317980925441/1046139494400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 7)) - (((142857/1000000) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 7)) - Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))) - (((142857/1000000) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 7)) - (((142857/1000000) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 7)) - Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))) - (((142857/1000000) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 7)) - Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((1945910/1000000 : ℝ)))) - (((142857/1000000) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - (((-9753/10000) : ℝ))| ≤ (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((1945910/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1945910/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1945910/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-9753/10000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - (((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-9753/10000) : ℝ)))
    have he : Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - (((-9753/10000) : ℝ))
        = (Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - (((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-9753/10000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((1945910/1000000 : ℝ))) + (((-22089/100000) : ℝ))| ≤ (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((1945910/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1945910/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1945910/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-22089/100000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1945910/1000000 : ℝ))) - (((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-22089/100000) : ℝ)))
    have he : Real.sin ((3/2) * ((1945910/1000000 : ℝ))) + (((-22089/100000) : ℝ))
        = (Real.sin ((3/2) * ((1945910/1000000 : ℝ))) - (((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-22089/100000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) - (((((-9753/10000) : ℝ) : ℝ) : ℂ) + ((((-22089/100000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 7) ((3/2) * ((1945910/1000000 : ℝ))) (((-9753/10000) : ℝ)) (((-22089/100000) : ℝ))
      ((((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/100000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 7 - (3/2) * ((1945910/1000000 : ℝ)) = (3/2) * (Real.log 7 - ((1945910/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 7 : ℝ) : ℂ) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 7)
    rw [show ((↑(-((3/2) * Real.log 7)) : ℂ)) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((142857/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((142857/1000000) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 7)) : ℝ)) : ℂ))) (b0 := ((((142857/1000000) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-9753/10000) : ℝ) : ℝ) : ℂ) + ((((-22089/100000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/1000000) : ℝ)) (β := ((11511760774179578193311669902981110600051135587175745116783281948938920435176317980925441/1046139494400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((783773/200000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ) : ℝ) : ℂ)) * ((((142857/1000000) : ℝ) : ℝ) : ℂ)
      * (((((-9753/10000) : ℝ) : ℝ) : ℂ) + ((((-22089/100000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((142857/1000000) : ℝ) : ℝ) : ℂ)‖ = (((142857/1000000) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((142857/1000000) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_8 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((601/1000000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((8 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 8 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 8 : ℝ)) : ℂ) + (((3/2) * Real.log 8 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 8 - ((2079442/1000000 : ℝ))| ≤ (((1/10000) : ℝ)) := log_8_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/100000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 8) ((2079442/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) - ((((1/8) : ℝ) : ℝ) : ℂ)‖ ≤ (((16124315051739136996264883562594387129715378827198130375987296846786019788440455639092629539553723521/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 8) ((2079442/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))) - (((1/8) : ℝ))| ≤ (((1864957989136996264883562594387129715378827198130375987296846786019788440455639092629539553723521/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((2079442/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((2079442/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((1/8) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))) (((1/8) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((2079442/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((1864957989136996264883562594387129715378827198130375987296846786019788440455639092629539553723521/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 8)) - (((1/8) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 8)) - Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))) - (((1/8) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 8)) - (((1/8) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 8)) - Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))) - (((1/8) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 8)) - Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((2079442/1000000 : ℝ)))) - (((1/8) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - (((-124969/125000) : ℝ))| ≤ (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((2079442/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2079442/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((2079442/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-124969/125000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - (((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-124969/125000) : ℝ)))
    have he : Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - (((-124969/125000) : ℝ))
        = (Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - (((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-124969/125000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((2079442/1000000 : ℝ))) + (((-22427/1000000) : ℝ))| ≤ (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((2079442/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2079442/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((2079442/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-22427/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((2079442/1000000 : ℝ))) - (((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-22427/1000000) : ℝ)))
    have he : Real.sin ((3/2) * ((2079442/1000000 : ℝ))) + (((-22427/1000000) : ℝ))
        = (Real.sin ((3/2) * ((2079442/1000000 : ℝ))) - (((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-22427/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) - (((((-124969/125000) : ℝ) : ℝ) : ℂ) + ((((-22427/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 8) ((3/2) * ((2079442/1000000 : ℝ))) (((-124969/125000) : ℝ)) (((-22427/1000000) : ℝ))
      ((((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/10000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 8 - (3/2) * ((2079442/1000000 : ℝ)) = (3/2) * (Real.log 8 - ((2079442/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 8 : ℝ) : ℂ) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 8)
    rw [show ((↑(-((3/2) * Real.log 8)) : ℂ)) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((1/8) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/8) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 8)) : ℝ)) : ℂ))) (b0 := ((((1/8) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-124969/125000) : ℝ) : ℝ) : ℂ) + ((((-22427/1000000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/100000) : ℝ)) (β := ((16124315051739136996264883562594387129715378827198130375987296846786019788440455639092629539553723521/159628218750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((4119163/1000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ) : ℝ) : ℂ)) * ((((1/8) : ℝ) : ℝ) : ℂ)
      * (((((-124969/125000) : ℝ) : ℝ) : ℂ) + ((((-22427/1000000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((1/8) : ℝ) : ℝ) : ℂ)‖ = (((1/8) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/8) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_9 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((123/200000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((9 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 9 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 9 : ℝ)) : ℂ) + (((3/2) * Real.log 9 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 9 - ((2197225/1000000 : ℝ))| ≤ (((1/10000) : ℝ)) := log_9_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/100000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 9) ((2197225/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) - ((((111111/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ (((45393337775033646453794009491747235094495384476401868547309685439072492660029205761/449313491550197514240000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 9) ((2197225/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))) - (((111111/1000000) : ℝ))| ≤ (((12675128463697515554009491747235094495384476401868547309685439072492660029205761/449313491550197514240000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((2197225/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((2197225/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((111111/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))) (((111111/1000000) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((2197225/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((12675128463697515554009491747235094495384476401868547309685439072492660029205761/449313491550197514240000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 9)) - (((111111/1000000) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 9)) - Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))) - (((111111/1000000) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 9)) - (((111111/1000000) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 9)) - Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))) - (((111111/1000000) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 9)) - Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((2197225/1000000 : ℝ)))) - (((111111/1000000) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - (((-988137/1000000) : ℝ))| ≤ (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((2197225/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2197225/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((2197225/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-988137/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - (((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-988137/1000000) : ℝ)))
    have he : Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - (((-988137/1000000) : ℝ))
        = (Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - (((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-988137/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((2197225/1000000 : ℝ))) + (((38409/250000) : ℝ))| ≤ (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((2197225/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2197225/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((2197225/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((38409/250000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((2197225/1000000 : ℝ))) - (((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((38409/250000) : ℝ)))
    have he : Real.sin ((3/2) * ((2197225/1000000 : ℝ))) + (((38409/250000) : ℝ))
        = (Real.sin ((3/2) * ((2197225/1000000 : ℝ))) - (((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((38409/250000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) - (((((-988137/1000000) : ℝ) : ℝ) : ℂ) + ((((38409/250000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 9) ((3/2) * ((2197225/1000000 : ℝ))) (((-988137/1000000) : ℝ)) (((38409/250000) : ℝ))
      ((((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/10000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 9 - (3/2) * ((2197225/1000000 : ℝ)) = (3/2) * (Real.log 9 - ((2197225/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 9 : ℝ) : ℂ) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 9)
    rw [show ((↑(-((3/2) * Real.log 9)) : ℂ)) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((111111/1000000) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((111111/1000000) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 9)) : ℝ)) : ℂ))) (b0 := ((((111111/1000000) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-988137/1000000) : ℝ) : ℝ) : ℂ) + ((((38409/250000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/100000) : ℝ)) (β := ((45393337775033646453794009491747235094495384476401868547309685439072492660029205761/449313491550197514240000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((343667/80000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ) : ℝ) : ℂ)) * ((((111111/1000000) : ℝ) : ℝ) : ℂ)
      * (((((-988137/1000000) : ℝ) : ℝ) : ℂ) + ((((38409/250000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((111111/1000000) : ℝ) : ℝ) : ℂ)‖ = (((111111/1000000) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((111111/1000000) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem tb_0_10 :
    ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ (((637/1000000) : ℝ)) := by
  have hgoal : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) * ((((Real.exp (-((((1) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((10 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 10 : ℝ) : ℂ) * ((1:ℂ) + ((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = (((((1) : ℝ) * Real.log 10 : ℝ)) : ℂ) + (((3/2) * Real.log 10 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ (((1/10000) : ℝ)) := log_10_bnd
  have hw : ‖(((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) - (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ) : ℝ) : ℂ))‖ ≤ (((17/100000) : ℝ)) := by
    have := ha_bound (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 10) ((2302585/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine this.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((1) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - ((((1/10) : ℝ) : ℝ) : ℂ)‖ ≤ (((6928631541710096951759409804627190509196429899534260736086041496024719044879488724415099692481/68559797904998400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1) : ℝ)) (Real.log 10) ((2302585/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))) - (((1/10) : ℝ))| ≤ (((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/68559797904998400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
      have hy : -((((1) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - (((1/10) : ℝ))| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))) (((1/10) : ℝ)) hy hyb hSA
      have hR : |(-((((1) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = (((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/68559797904998400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1) : ℝ)) * Real.log 10)) - (((1/10) : ℝ))|
        ≤ |Real.exp (-((((1) : ℝ)) * Real.log 10)) - Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ))))|
          + |Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))) - (((1/10) : ℝ))| := by
      have hsub : Real.exp (-((((1) : ℝ)) * Real.log 10)) - (((1/10) : ℝ))
          = (Real.exp (-((((1) : ℝ)) * Real.log 10)) - Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))))
            + (Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))) - (((1/10) : ℝ))) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1) : ℝ)) * Real.log 10)) - Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((1) : ℝ)) * ((2302585/1000000 : ℝ)))) - (((1/10) : ℝ)))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hcS : |Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - (((-951653/1000000) : ℝ))| ≤ (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hc := cos_bound_gen ((3/2) * ((2302585/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2302585/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ))
        = (((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((2302585/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hc
    have hround : |(((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-951653/1000000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - (((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-951653/1000000) : ℝ)))
    have he : Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - (((-951653/1000000) : ℝ))
        = (Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - (((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) - (((-951653/1000000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hc]
  have hsS : |Real.sin ((3/2) * ((2302585/1000000 : ℝ))) + (((153619/500000) : ℝ))| ≤ (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ) := by
    have hs := sin_bound_gen ((3/2) * ((2302585/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2302585/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ))
        = (((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((2302585/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by norm_num
    rw [hR] at hs
    have hround : |(((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((153619/500000) : ℝ))| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((2302585/1000000 : ℝ))) - (((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) ((((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((153619/500000) : ℝ)))
    have he : Real.sin ((3/2) * ((2302585/1000000 : ℝ))) + (((153619/500000) : ℝ))
        = (Real.sin ((3/2) * ((2302585/1000000 : ℝ))) - (((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) + ((((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((153619/500000) : ℝ))) := by ring
    rw [he]
    linarith [hround, h1, hs]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - (((((-951653/1000000) : ℝ) : ℝ) : ℂ) + ((((153619/500000) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ (((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) (((-951653/1000000) : ℝ)) (((153619/500000) : ℝ))
      ((((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (1/1000000:ℝ)) ((3/2) * (((1/10000) : ℝ))) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast; ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast; ring] at h
    exact le_of_eq h
  have hbd : ‖((((1/10) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/10) : ℝ))]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ))) (a0 := (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ) : ℝ) : ℂ)))
    (b := ((((Real.exp (-((((1) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := ((((1/10) : ℝ) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℝ) : ℂ) + ((((153619/500000) : ℝ) : ℝ) : ℂ) * Complex.I)
    (α := ((17/100000) : ℝ)) (β := ((6928631541710096951759409804627190509196429899534260736086041496024719044879488724415099692481/68559797904998400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((1781551/400000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - (((0 : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ) : ℝ) : ℂ)) * ((((1/10) : ℝ) : ℝ) : ℂ)
      * (((((-951653/1000000) : ℝ) : ℝ) : ℂ) + ((((153619/500000) : ℝ) : ℝ) : ℂ) * Complex.I) = ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖((((1/10) : ℝ) : ℝ) : ℂ)‖ = (((1/10) : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < ((1/10) : ℝ))]
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


/-! ## Numerical core III: the remaining four grid points, boundary bounds, assemblies

`cs_n`: `c`-independent `cos`/`sin` Taylor bounds; `tb_k_n`: per-term bounds for `k = 1..4`;
`bb_k`: boundary-term bounds; `norm_rat_le`: modulus of an explicit rational complex;
`aux_k`: the leaf assemblies (eleven rational boxes, then `9/10`). -/

private theorem norm_rat_le (x y d : ℝ) (hd : 0 ≤ d) (hxy : x ^ 2 + y ^ 2 ≤ d ^ 2) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ d := by
  have hsq : ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ d ^ 2 := by
    rw [hsq]
    exact hxy
  exact (sq_le_sq₀ (norm_nonneg _) hd).mp h2

private theorem cs_2 :
    |Real.cos ((3/2) * ((693147/1000000 : ℝ))) - ((506461/1000000) : ℝ)| ≤ ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((693147/1000000 : ℝ))) + ((-862263/1000000) : ℝ)| ≤ ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((693147/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((693147/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((693147/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((506461/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((693147/1000000 : ℝ))) - ((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((506461/1000000) : ℝ))
    have he : Real.cos ((3/2) * ((693147/1000000 : ℝ))) - ((506461/1000000) : ℝ) = (Real.cos ((3/2) * ((693147/1000000 : ℝ))) - ((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((4673355654422589388952820603253883620245325066766190159104080700607011795139288666084116768329/9227468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((506461/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((693147/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((693147/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((693147/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-862263/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((693147/1000000 : ℝ))) - ((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-862263/1000000) : ℝ))
    have he : Real.sin ((3/2) * ((693147/1000000 : ℝ))) + ((-862263/1000000) : ℝ) = (Real.sin ((3/2) * ((693147/1000000 : ℝ))) - ((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((79565022077695292278559137631324685434534185390913811538658117007042602931204783095234031285616941363/92274688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-862263/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_3 :
    |Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - ((-15409/200000) : ℝ)| ≤ ((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((1098612/1000000 : ℝ))) + ((-249257/250000) : ℝ)| ≤ ((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((1098612/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1098612/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1098612/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-15409/200000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - ((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-15409/200000) : ℝ))
    have he : Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - ((-15409/200000) : ℝ) = (Real.cos ((3/2) * ((1098612/1000000 : ℝ))) - ((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-1687050120426035927515238028575109099636248002771613527356127862454865290531635060937227/21896875000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-15409/200000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((1098612/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1098612/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1098612/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-249257/250000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1098612/1000000 : ℝ))) - ((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-249257/250000) : ℝ))
    have he : Real.sin ((3/2) * ((1098612/1000000 : ℝ))) + ((-249257/250000) : ℝ) = (Real.sin ((3/2) * ((1098612/1000000 : ℝ))) - ((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((54579471682020096236948647690415246441492964180999246865883467915961652905879321692608407792769/54742187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-249257/250000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_4 :
    |Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - ((-243497/500000) : ℝ)| ≤ ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((1386294/1000000 : ℝ))) + ((-174681/200000) : ℝ)| ≤ ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((1386294/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1386294/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1386294/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-243497/500000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - ((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-243497/500000) : ℝ))
    have he : Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - ((-243497/500000) : ℝ) = (Real.cos ((3/2) * ((1386294/1000000 : ℝ))) - ((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-274274992989012351608803805400513663172427653855626407575965552834924543450419915883231671/563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-243497/500000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((1386294/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1386294/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1386294/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-174681/200000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1386294/1000000 : ℝ))) - ((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-174681/200000) : ℝ))
    have he : Real.sin ((3/2) * ((1386294/1000000 : ℝ))) + ((-174681/200000) : ℝ) = (Real.sin ((3/2) * ((1386294/1000000 : ℝ))) - ((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((2459509451137605022115590049881860177549802581614256732674233341426207703323615337521285616941363/2816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-174681/200000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_5 :
    |Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - ((-373441/500000) : ℝ)| ≤ ((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((1609438/1000000 : ℝ))) + ((-664957/1000000) : ℝ)| ≤ ((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((1609438/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1609438/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1609438/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-373441/500000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - ((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-373441/500000) : ℝ))
    have he : Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - ((-373441/500000) : ℝ) = (Real.cos ((3/2) * ((1609438/1000000 : ℝ))) - ((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-267950226313684939657119476140413636964325395674103946065739814668266684751095783450844666243/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-373441/500000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((1609438/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1609438/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1609438/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-664957/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1609438/1000000 : ℝ))) - ((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-664957/1000000) : ℝ))
    have he : Real.sin ((3/2) * ((1609438/1000000 : ℝ))) + ((-664957/1000000) : ℝ) = (Real.sin ((3/2) * ((1609438/1000000 : ℝ))) - ((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((1192793740252804975416417532695885149515666122670155648868857420930099455740722715837743731025599283/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-664957/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_6 :
    |Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - ((-5617/6250) : ℝ)| ≤ ((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((1791759/1000000 : ℝ))) + ((-438523/1000000) : ℝ)| ≤ ((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((1791759/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1791759/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1791759/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-5617/6250) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - ((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-5617/6250) : ℝ))
    have he : Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - ((-5617/6250) : ℝ) = (Real.cos ((3/2) * ((1791759/1000000 : ℝ))) - ((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-5282587051700698744134118092364132067278848188785445648931334855345393959957117524187878958551363/5877897625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-5617/6250) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((1791759/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1791759/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1791759/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-438523/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1791759/1000000 : ℝ))) - ((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-438523/1000000) : ℝ))
    have he : Real.sin ((3/2) * ((1791759/1000000 : ℝ))) + ((-438523/1000000) : ℝ) = (Real.sin ((3/2) * ((1791759/1000000 : ℝ))) - ((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((25775908066040739387021818987489430152649339931129901004015619252683565231601156292861104761104968382483/58778976256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-438523/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_7 :
    |Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - ((-9753/10000) : ℝ)| ≤ ((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((1945910/1000000 : ℝ))) + ((-22089/100000) : ℝ)| ≤ ((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((1945910/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1945910/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((1945910/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-9753/10000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - ((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-9753/10000) : ℝ))
    have he : Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - ((-9753/10000) : ℝ) = (Real.cos ((3/2) * ((1945910/1000000 : ℝ))) - ((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-57327127051321790305202368726179747698866147761181886070230684151593637929133126563/58778976256000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-9753/10000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((1945910/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((1945910/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((1945910/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-22089/100000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((1945910/1000000 : ℝ))) - ((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-22089/100000) : ℝ))
    have he : Real.sin ((3/2) * ((1945910/1000000 : ℝ))) + ((-22089/100000) : ℝ) = (Real.sin ((3/2) * ((1945910/1000000 : ℝ))) - ((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((1180337928466065138438573259333000272621890659472760925440935402159084306710754160816297/5343543296000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-22089/100000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_8 :
    |Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - ((-124969/125000) : ℝ)| ≤ ((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((2079442/1000000 : ℝ))) + ((-22427/1000000) : ℝ)| ≤ ((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((2079442/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2079442/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((2079442/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-124969/125000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - ((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-124969/125000) : ℝ))
    have he : Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - ((-124969/125000) : ℝ) = (Real.cos ((3/2) * ((2079442/1000000 : ℝ))) - ((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-358669493895603590268629475966689566067726682278361421209880968051226952537959011204527593523/358758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-124969/125000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((2079442/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2079442/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((2079442/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-22427/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((2079442/1000000 : ℝ))) - ((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-22427/1000000) : ℝ))
    have he : Real.sin ((3/2) * ((2079442/1000000 : ℝ))) + ((-22427/1000000) : ℝ) = (Real.sin ((3/2) * ((2079442/1000000 : ℝ))) - ((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((40229531958073703163775260069003879899641947271889141682820873107816968857492942588813365934672917/1793792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((-22427/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_9 :
    |Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - ((-988137/1000000) : ℝ)| ≤ ((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((2197225/1000000 : ℝ))) + ((38409/250000) : ℝ)| ≤ ((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((2197225/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2197225/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((2197225/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-988137/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - ((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-988137/1000000) : ℝ))
    have he : Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - ((-988137/1000000) : ℝ) = (Real.cos ((3/2) * ((2197225/1000000 : ℝ))) - ((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-155911790407841760534223374545918487942682812664487487561217277848694567148803/157783612944925327360000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-988137/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((2197225/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2197225/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((2197225/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((38409/250000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((2197225/1000000 : ℝ))) - ((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((38409/250000) : ℝ))
    have he : Real.sin ((3/2) * ((2197225/1000000 : ℝ))) + ((38409/250000) : ℝ) = (Real.sin ((3/2) * ((2197225/1000000 : ℝ))) - ((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-9696478043071141725585311163233457500592494167146738743383721935753852914541146867/63113445177970130944000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((38409/250000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]

private theorem cs_10 :
    |Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - ((-951653/1000000) : ℝ)| ≤ ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) ∧
    |Real.sin ((3/2) * ((2302585/1000000 : ℝ))) + ((153619/500000) : ℝ)| ≤ ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
  constructor
  · have hc := cos_bound_gen ((3/2) * ((2302585/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2302585/1000000 : ℝ)))^(2*j) / ((2*j).factorial:ℝ)) = ((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hc
    have hR : |((3/2) * ((2302585/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hc
    have hround : |((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-951653/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - ((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-951653/1000000) : ℝ))
    have he : Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - ((-951653/1000000) : ℝ) = (Real.cos ((3/2) * ((2302585/1000000 : ℝ))) - ((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-916474841866875046875518125245020395265620314917154467262154986634124151123235015772507/963034746978304000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) - ((-951653/1000000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hc]
  · have hs := sin_bound_gen ((3/2) * ((2302585/1000000 : ℝ))) 8 (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ Finset.range 8, (-1:ℝ)^j * ((3/2) * ((2302585/1000000 : ℝ)))^(2*j+1) / ((2*j+1).factorial:ℝ)) = ((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hs
    have hR : |((3/2) * ((2302585/1000000 : ℝ)))| ^ (2*8) / ((2*8).factorial:ℝ) * 2 = ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      norm_num
    rw [hR] at hs
    have hround : |((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153619/500000) : ℝ)| ≤ (1/1000000:ℝ) := by norm_num
    have h1 := abs_add_le (Real.sin ((3/2) * ((2302585/1000000 : ℝ))) - ((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153619/500000) : ℝ))
    have he : Real.sin ((3/2) * ((2302585/1000000 : ℝ))) + ((153619/500000) : ℝ) = (Real.sin ((3/2) * ((2302585/1000000 : ℝ))) - ((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) + (((-53796455485456686513645928677917002954557088802813873665023596624721082797595716239864327829/175097226723328000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153619/500000) : ℝ)) := by ring
    rw [he]
    linarith [hround, h1, hs]


private theorem tb_1_1 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := by
  have hlog1 : Complex.log ((1:ℕ):ℂ) = 0 := by
    rw [← Complex.natCast_log]
    simp
  have hpow1 : ((1:ℕ):ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [hlog1, hpow1]
  norm_num

private theorem tb_1_2 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2885860774165020538279198247009830692968264261663689683141488889493802705696837488182534190391546955690061278348867015033036749/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 2 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 2 : ℝ)) : ℂ) + (((3/2) * Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 2 - ((693147/1000000 : ℝ))| ≤ ((1/1000000) : ℝ) := log_2_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/10000000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 2) ((693147/1000000 : ℝ)) (17/10) (((1/1000000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) - (((60371/125000) : ℝ) : ℂ)‖ ≤ ((30266097672746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 2) ((693147/1000000 : ℝ)) (((1/1000000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((60371/125000) : ℝ)| ≤ ((8746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((693147/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((693147/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((60371/125000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))) ((60371/125000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((693147/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((8746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 2)) - ((60371/125000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 2)) - Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((60371/125000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 2)) - ((60371/125000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 2)) - Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((60371/125000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 2)) - Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((60371/125000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_2
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) - ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 2) ((3/2) * ((693147/1000000 : ℝ))) ((506461/1000000) : ℝ) ((-862263/1000000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/1000000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 2 - (3/2) * ((693147/1000000 : ℝ)) = (3/2) * (Real.log 2 - ((693147/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 2 : ℝ) : ℂ) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 2)
    rw [show ((↑(-((3/2) * Real.log 2)) : ℂ)) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((60371/125000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 2)) : ℝ)) : ℂ))) (b0 := (((60371/125000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/10000000) : ℝ)) (β := ((30266097672746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((40101263/20000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ) * (((60371/125000) : ℝ) : ℂ)
      * ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I) = ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((60371/125000) : ℝ) : ℂ)‖ = ((60371/125000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_3 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((25840003629872974999988090204664311715516679919044418430996360499278229747031604147059580433239275974892397074733751363/421093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((3 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 3 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 3 : ℝ)) : ℂ) + (((3/2) * Real.log 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 3 - ((1098612/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_3_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 3) ((1098612/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) - (((315517/1000000) : ℝ) : ℂ)‖ ≤ ((513906291988915858687411565472987405321689811601763069187441238039713227097430152012933397081827343598681640121/44687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 3) ((1098612/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((315517/1000000) : ℝ)| ≤ ((41988915858687411565472987405321689811601763069187441238039713227097430152012933397081827343598681640121/44687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((1098612/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((315517/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))) ((315517/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((41988915858687411565472987405321689811601763069187441238039713227097430152012933397081827343598681640121/44687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 3)) - ((315517/1000000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 3)) - Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((315517/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 3)) - ((315517/1000000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 3)) - Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((315517/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 3)) - Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((315517/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_3
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) - ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 3) ((3/2) * ((1098612/1000000 : ℝ))) ((-15409/200000) : ℝ) ((-249257/250000) : ℝ)
      (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 3 - (3/2) * ((1098612/1000000 : ℝ)) = (3/2) * (Real.log 3 - ((1098612/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 3 : ℝ) : ℂ) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 3)
    rw [show ((↑(-((3/2) * Real.log 3)) : ℂ)) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((315517/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 3)) : ℝ)) : ℂ))) (b0 := (((315517/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((513906291988915858687411565472987405321689811601763069187441238039713227097430152012933397081827343598681640121/44687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((12964937/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ) * (((315517/1000000) : ℝ) : ℂ)
      * ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I) = ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((315517/1000000) : ℝ) : ℂ)‖ = ((315517/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_4 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 4 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 4 : ℝ)) : ℂ) + (((3/2) * Real.log 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 4 - ((1386294/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_4_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 4) ((1386294/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) - (((116629/500000) : ℝ) : ℂ)‖ ≤ ((23879688746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 4) ((1386294/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((116629/500000) : ℝ)| ≤ ((8746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((1386294/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((116629/500000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))) ((116629/500000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((8746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 4)) - ((116629/500000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 4)) - Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((116629/500000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 4)) - ((116629/500000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 4)) - Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((116629/500000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 4)) - Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((116629/500000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_4
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) - ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 4) ((3/2) * ((1386294/1000000 : ℝ))) ((-243497/500000) : ℝ) ((-174681/200000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 4 - (3/2) * ((1386294/1000000 : ℝ)) = (3/2) * (Real.log 4 - ((1386294/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 4 : ℝ) : ℂ) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 4)
    rw [show ((↑(-((3/2) * Real.log 4)) : ℂ)) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((116629/500000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 4)) : ℝ)) : ℂ))) (b0 := (((116629/500000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((23879688746762246069148538450605100425508402119859876053222364427807859414340820726880144691724230465747668265105117/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((30101263/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ) * (((116629/500000) : ℝ) : ℂ)
      * ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I) = ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((116629/500000) : ℝ) : ℂ)‖ = ((116629/500000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_5 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((5 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 5 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 5 : ℝ)) : ℂ) + (((3/2) * Real.log 5 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 5 - ((1609438/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_5_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 5) ((1609438/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) - (((23067/125000) : ℝ) : ℂ)‖ ≤ ((33680598491968844211173482000633099471502785117227800506373304602442077789936072301528792917899321381151637604201081/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 5) ((1609438/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((23067/125000) : ℝ)| ≤ ((1238491968844211173482000633099471502785117227800506373304602442077789936072301528792917899321381151637604201081/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((1609438/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((23067/125000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))) ((23067/125000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((1238491968844211173482000633099471502785117227800506373304602442077789936072301528792917899321381151637604201081/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 5)) - ((23067/125000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 5)) - Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((23067/125000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 5)) - ((23067/125000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 5)) - Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((23067/125000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 5)) - Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((23067/125000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_5
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) - ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 5) ((3/2) * ((1609438/1000000 : ℝ))) ((-373441/500000) : ℝ) ((-664957/1000000) : ℝ)
      (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 5 - (3/2) * ((1609438/1000000 : ℝ)) = (3/2) * (Real.log 5 - ((1609438/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 5 : ℝ) : ℂ) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 5)
    rw [show ((↑(-((3/2) * Real.log 5)) : ℂ)) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((23067/125000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 5)) : ℝ)) : ℂ))) (b0 := (((23067/125000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((33680598491968844211173482000633099471502785117227800506373304602442077789936072301528792917899321381151637604201081/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((33336851/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ) * (((23067/125000) : ℝ) : ℂ)
      * ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I) = ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((23067/125000) : ℝ) : ℂ)‖ = ((23067/125000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_6 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((6 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 6 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 6 : ℝ)) : ℂ) + (((3/2) * Real.log 6 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 6 - ((1791759/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_6_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 6) ((1791759/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) - (((30477/200000) : ℝ) : ℂ)‖ ≤ ((20345175127180046045365738383077727362086898497297869207508033562793445394865936337306283058541053314754313425985592248441/191931351040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 6) ((1791759/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((30477/200000) : ℝ)| ≤ ((451916940046045365738383077727362086898497297869207508033562793445394865936337306283058541053314754313425985592248441/191931351040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((1791759/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((30477/200000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))) ((30477/200000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((451916940046045365738383077727362086898497297869207508033562793445394865936337306283058541053314754313425985592248441/191931351040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 6)) - ((30477/200000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 6)) - Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((30477/200000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 6)) - ((30477/200000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 6)) - Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((30477/200000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 6)) - Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((30477/200000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_6
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) - ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 6) ((3/2) * ((1791759/1000000 : ℝ))) ((-5617/6250) : ℝ) ((-438523/1000000) : ℝ)
      (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 6 - (3/2) * ((1791759/1000000 : ℝ)) = (3/2) * (Real.log 6 - ((1791759/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 6 : ℝ) : ℂ) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 6)
    rw [show ((↑(-((3/2) * Real.log 6)) : ℂ)) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((30477/200000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 6)) : ℝ)) : ℂ))) (b0 := (((30477/200000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((20345175127180046045365738383077727362086898497297869207508033562793445394865936337306283058541053314754313425985592248441/191931351040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((71961011/20000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ) * (((30477/200000) : ℝ) : ℂ)
      * ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I) = ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((30477/200000) : ℝ) : ℂ)‖ = ((30477/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_7 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((7 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 7 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 7 : ℝ)) : ℂ) + (((3/2) * Real.log 7 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 7 - ((1945910/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_7_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 7) ((1945910/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) - (((129613/1000000) : ℝ) : ℂ)‖ ≤ ((220890311657443241118940074281669912197696739597798881776606659130674204719417500967984956277271875250041/19193135104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 7) ((1945910/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((129613/1000000) : ℝ)| ≤ ((169257961443241118940074281669912197696739597798881776606659130674204719417500967984956277271875250041/19193135104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((1945910/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((129613/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))) ((129613/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((169257961443241118940074281669912197696739597798881776606659130674204719417500967984956277271875250041/19193135104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 7)) - ((129613/1000000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 7)) - Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((129613/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 7)) - ((129613/1000000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 7)) - Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((129613/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 7)) - Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((129613/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_7
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) - ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 7) ((3/2) * ((1945910/1000000 : ℝ))) ((-9753/10000) : ℝ) ((-22089/100000) : ℝ)
      (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 7 - (3/2) * ((1945910/1000000 : ℝ)) = (3/2) * (Real.log 7 - ((1945910/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 7 : ℝ) : ℂ) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 7)
    rw [show ((↑(-((3/2) * Real.log 7)) : ℂ)) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((129613/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 7)) : ℝ)) : ℂ))) (b0 := (((129613/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((220890311657443241118940074281669912197696739597798881776606659130674204719417500967984956277271875250041/19193135104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((7643139/2000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ) * (((129613/1000000) : ℝ) : ℂ)
      * ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I) = ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((129613/1000000) : ℝ) : ℂ)‖ = ((129613/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_8 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((8 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 8 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 8 : ℝ)) : ℂ) + (((3/2) * Real.log 8 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 8 - ((2079442/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_8_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 8) ((2079442/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) - (((7041/62500) : ℝ) : ℂ)‖ ≤ ((310510528572768848561028402316166708577224279438272122930707040964655419530756216196590869444845868920782966099696121/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 8) ((2079442/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((7041/62500) : ℝ)| ≤ ((74688572768848561028402316166708577224279438272122930707040964655419530756216196590869444845868920782966099696121/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((2079442/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((7041/62500) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))) ((7041/62500) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((74688572768848561028402316166708577224279438272122930707040964655419530756216196590869444845868920782966099696121/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 8)) - ((7041/62500) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 8)) - Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((7041/62500) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 8)) - ((7041/62500) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 8)) - Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((7041/62500) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 8)) - Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((7041/62500) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_8
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) - ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 8) ((3/2) * ((2079442/1000000 : ℝ))) ((-124969/125000) : ℝ) ((-22427/1000000) : ℝ)
      (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 8 - (3/2) * ((2079442/1000000 : ℝ)) = (3/2) * (Real.log 8 - ((2079442/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 8 : ℝ) : ℂ) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 8)
    rw [show ((↑(-((3/2) * Real.log 8)) : ℂ)) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((7041/62500) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 8)) : ℝ)) : ℂ))) (b0 := (((7041/62500) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((310510528572768848561028402316166708577224279438272122930707040964655419530756216196590869444845868920782966099696121/2928640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((40151909/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ) * (((7041/62500) : ℝ) : ℂ)
      * ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I) = ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((7041/62500) : ℝ) : ℂ)‖ = ((7041/62500) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_9 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((9 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 9 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 9 : ℝ)) : ℂ) + (((3/2) * Real.log 9 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 9 - ((2197225/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_9_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 9) ((2197225/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) - (((99551/1000000) : ℝ) : ℂ)‖ ≤ ((874306826883142398402389380994019677817605705488032140018987502030867786230222738033964700862922361/8243388757938955878400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 9) ((2197225/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((99551/1000000) : ℝ)| ≤ ((507618541613075291989380994019677817605705488032140018987502030867786230222738033964700862922361/8243388757938955878400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((2197225/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((99551/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))) ((99551/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((507618541613075291989380994019677817605705488032140018987502030867786230222738033964700862922361/8243388757938955878400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 9)) - ((99551/1000000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 9)) - Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((99551/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 9)) - ((99551/1000000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 9)) - Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((99551/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 9)) - Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((99551/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_9
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) - ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 9) ((3/2) * ((2197225/1000000 : ℝ))) ((-988137/1000000) : ℝ) ((38409/250000) : ℝ)
      (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 9 - (3/2) * ((2197225/1000000 : ℝ)) = (3/2) * (Real.log 9 - ((2197225/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 9 : ℝ) : ℂ) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 9)
    rw [show ((↑(-((3/2) * Real.log 9)) : ℂ)) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((99551/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 9)) : ℝ)) : ℂ))) (b0 := (((99551/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((874306826883142398402389380994019677817605705488032140018987502030867786230222738033964700862922361/8243388757938955878400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((3348781/800000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ) * (((99551/1000000) : ℝ) : ℂ)
      * ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I) = ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((99551/1000000) : ℝ) : ℂ)‖ = ((99551/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_1_10 :
    ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) * ((((Real.exp (-((((21/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((10 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 10 : ℝ) : ℂ) * ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((21/20) : ℝ)) * Real.log 10 : ℝ)) : ℂ) + (((3/2) * Real.log 10 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have hw : ‖((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) - (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 10) ((2302585/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((21/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((713/8000) : ℝ) : ℂ)‖ ≤ ((133495054189763129254774593968869001956705210784280178339377487737284018240588814612223196331237994671620641081/1257841302175744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((21/20) : ℝ)) (Real.log 10) ((2302585/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((713/8000) : ℝ)| ≤ ((163876159134265254774593968869001956705210784280178339377487737284018240588814612223196331237994671620641081/1257841302175744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((21/20) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((713/8000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ((713/8000) : ℝ) hy hyb hSA
      have hR : |(-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((163876159134265254774593968869001956705210784280178339377487737284018240588814612223196331237994671620641081/1257841302175744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((21/20) : ℝ)) * Real.log 10)) - ((713/8000) : ℝ)|
        ≤ |Real.exp (-((((21/20) : ℝ)) * Real.log 10)) - Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ))))|
          + |Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((713/8000) : ℝ)| := by
      have hsub : Real.exp (-((((21/20) : ℝ)) * Real.log 10)) - ((713/8000) : ℝ)
          = (Real.exp (-((((21/20) : ℝ)) * Real.log 10)) - Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))))
            + (Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((713/8000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((21/20) : ℝ)) * Real.log 10)) - Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((21/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((713/8000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_10
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((713/8000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ))) (a0 := (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((21/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((713/8000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((133495054189763129254774593968869001956705210784280178339377487737284018240588814612223196331237994671620641081/1257841302175744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((17354993/4000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ) * (((713/8000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((713/8000) : ℝ) : ℂ)‖ = ((713/8000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_1 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := by
  have hlog1 : Complex.log ((1:ℕ):ℂ) = 0 := by
    rw [← Complex.natCast_log]
    simp
  have hpow1 : ((1:ℕ):ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [hlog1, hpow1]
  norm_num

private theorem tb_2_2 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1248732642435417942748572869227845055902326473462505451354210215405861031620735540517796108297041093363614941655850602791/131072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 2 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 2 : ℝ)) : ℂ) + (((3/2) * Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 2 - ((693147/1000000 : ℝ))| ≤ ((1/1000000) : ℝ) := log_2_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/10000000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 2) ((693147/1000000 : ℝ)) (17/10) (((1/1000000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) - (((466517/1000000) : ℝ) : ℂ)‖ ≤ ((43008000025540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 2) ((693147/1000000 : ℝ)) (((1/1000000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))) - ((466517/1000000) : ℝ)| ≤ ((25540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((693147/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((693147/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((466517/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))) ((466517/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((693147/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((25540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 2)) - ((466517/1000000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 2)) - Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))) - ((466517/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 2)) - ((466517/1000000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 2)) - Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))) - ((466517/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 2)) - Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((693147/1000000 : ℝ)))) - ((466517/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_2
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) - ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 2) ((3/2) * ((693147/1000000 : ℝ))) ((506461/1000000) : ℝ) ((-862263/1000000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/1000000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 2 - (3/2) * ((693147/1000000 : ℝ)) = (3/2) * (Real.log 2 - ((693147/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 2 : ℝ) : ℂ) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 2)
    rw [show ((↑(-((3/2) * Real.log 2)) : ℂ)) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((466517/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 2)) : ℝ)) : ℂ))) (b0 := (((466517/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/10000000) : ℝ)) (β := ((43008000025540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((9852029/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ) * (((466517/1000000) : ℝ) : ℂ)
      * ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I) = ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((466517/1000000) : ℝ) : ℂ)‖ = ((466517/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_3 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((79908578573929092136048890813429868932568745601231098467214615880854880335496729708131886575192067884646355378586103/1336479187011718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((3 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 3 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 3 : ℝ)) : ℂ) + (((3/2) * Real.log 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 3 - ((1098612/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_3_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 3) ((1098612/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) - (((298653/1000000) : ℝ) : ℂ)‖ ≤ ((36449438380803113508373005927629879424142448992162503659854739228623192302563827874001535972470441518331099/3037452697753906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 3) ((1098612/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((298653/1000000) : ℝ)| ≤ ((6007756238508373005927629879424142448992162503659854739228623192302563827874001535972470441518331099/3037452697753906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((1098612/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((298653/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))) ((298653/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((6007756238508373005927629879424142448992162503659854739228623192302563827874001535972470441518331099/3037452697753906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 3)) - ((298653/1000000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 3)) - Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((298653/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 3)) - ((298653/1000000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 3)) - Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((298653/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 3)) - Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((298653/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_3
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) - ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 3) ((3/2) * ((1098612/1000000 : ℝ))) ((-15409/200000) : ℝ) ((-249257/250000) : ℝ)
      (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 3 - (3/2) * ((1098612/1000000 : ℝ)) = (3/2) * (Real.log 3 - ((1098612/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 3 : ℝ) : ℂ) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 3)
    rw [show ((↑(-((3/2) * Real.log 3)) : ℂ)) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((298653/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 3)) : ℝ)) : ℂ))) (b0 := (((298653/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((36449438380803113508373005927629879424142448992162503659854739228623192302563827874001535972470441518331099/3037452697753906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((3172571/1250000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ) * (((298653/1000000) : ℝ) : ℂ)
      * ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I) = ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((298653/1000000) : ℝ) : ℂ)‖ = ((298653/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_4 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 4 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 4 : ℝ)) : ℂ) + (((3/2) * Real.log 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 4 - ((1386294/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_4_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 4) ((1386294/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) - (((108819/500000) : ℝ) : ℂ)‖ ≤ ((34687525540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 4) ((1386294/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((108819/500000) : ℝ)| ≤ ((25540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((1386294/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((108819/500000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))) ((108819/500000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((25540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 4)) - ((108819/500000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 4)) - Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((108819/500000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 4)) - ((108819/500000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 4)) - Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((108819/500000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 4)) - Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((108819/500000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_4
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) - ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 4) ((3/2) * ((1386294/1000000 : ℝ))) ((-243497/500000) : ℝ) ((-174681/200000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 4 - (3/2) * ((1386294/1000000 : ℝ)) = (3/2) * (Real.log 4 - ((1386294/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 4 : ℝ) : ℂ) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 4)
    rw [show ((↑(-((3/2) * Real.log 4)) : ℂ)) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((108819/500000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 4)) : ℝ)) : ℂ))) (b0 := (((108819/500000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((34687525540469905381376449981141224950522760754915593313838262484702763961019162749566482842695370144114841527/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((7352029/2500000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ) * (((108819/500000) : ℝ) : ℂ)
      * ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I) = ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((108819/500000) : ℝ) : ℂ)‖ = ((108819/500000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_5 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((5 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 5 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 5 : ℝ)) : ℂ) + (((3/2) * Real.log 5 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 5 - ((1609438/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_5_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 5) ((1609438/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) - (((42567/250000) : ℝ) : ℂ)‖ ≤ ((1741527930917470794967943426555377499657615393620584486503293923201650379511809056638554320481939455008585729980131/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 5) ((1609438/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((42567/250000) : ℝ)| ≤ ((129180917470794967943426555377499657615393620584486503293923201650379511809056638554320481939455008585729980131/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((1609438/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((42567/250000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))) ((42567/250000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((129180917470794967943426555377499657615393620584486503293923201650379511809056638554320481939455008585729980131/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 5)) - ((42567/250000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 5)) - Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((42567/250000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 5)) - ((42567/250000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 5)) - Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((42567/250000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 5)) - Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((42567/250000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_5
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) - ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 5) ((3/2) * ((1609438/1000000 : ℝ))) ((-373441/500000) : ℝ) ((-664957/1000000) : ℝ)
      (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 5 - (3/2) * ((1609438/1000000 : ℝ)) = (3/2) * (Real.log 5 - ((1609438/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 5 : ℝ) : ℂ) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 5)
    rw [show ((↑(-((3/2) * Real.log 5)) : ℂ)) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((42567/250000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 5)) : ℝ)) : ℂ))) (b0 := (((42567/250000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((1741527930917470794967943426555377499657615393620584486503293923201650379511809056638554320481939455008585729980131/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((8133033/2500000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ) * (((42567/250000) : ℝ) : ℂ)
      * ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I) = ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((42567/250000) : ℝ) : ℂ)‖ = ((42567/250000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_6 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((6 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 6 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 6 : ℝ)) : ℂ) + (((3/2) * Real.log 6 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 6 - ((1791759/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_6_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 6) ((1791759/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) - (((139327/1000000) : ℝ) : ℂ)‖ ≤ ((1448144020083746542235791554118813618294542410708528702469024139734395473327657900564200643920271831833397048676785179/13045760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 6) ((1791759/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((139327/1000000) : ℝ)| ≤ ((64660083746542235791554118813618294542410708528702469024139734395473327657900564200643920271831833397048676785179/13045760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((1791759/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((139327/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))) ((139327/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((64660083746542235791554118813618294542410708528702469024139734395473327657900564200643920271831833397048676785179/13045760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 6)) - ((139327/1000000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 6)) - Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((139327/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 6)) - ((139327/1000000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 6)) - Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((139327/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 6)) - Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((139327/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_6
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) - ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 6) ((3/2) * ((1791759/1000000 : ℝ))) ((-5617/6250) : ℝ) ((-438523/1000000) : ℝ)
      (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 6 - (3/2) * ((1791759/1000000 : ℝ)) = (3/2) * (Real.log 6 - ((1791759/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 6 : ℝ) : ℂ) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 6)
    rw [show ((↑(-((3/2) * Real.log 6)) : ℂ)) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((139327/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 6)) : ℝ)) : ℂ))) (b0 := (((139327/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((1448144020083746542235791554118813618294542410708528702469024139734395473327657900564200643920271831833397048676785179/13045760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((17542313/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ) * (((139327/1000000) : ℝ) : ℂ)
      * ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I) = ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((139327/1000000) : ℝ) : ℂ)‖ = ((139327/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_7 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((7 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 7 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 7 : ℝ)) : ℂ) + (((3/2) * Real.log 7 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 7 - ((1945910/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_7_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 7) ((1945910/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) - (((29399/250000) : ℝ) : ℂ)‖ ≤ ((11430085301398578876296618604188440802494099039922475728238841324551944806035368695784047087857169477091/951035904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 7) ((1945910/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((29399/250000) : ℝ)| ≤ ((17654453398578876296618604188440802494099039922475728238841324551944806035368695784047087857169477091/951035904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((1945910/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((29399/250000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))) ((29399/250000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((17654453398578876296618604188440802494099039922475728238841324551944806035368695784047087857169477091/951035904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 7)) - ((29399/250000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 7)) - Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((29399/250000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 7)) - ((29399/250000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 7)) - Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((29399/250000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 7)) - Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((29399/250000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_7
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) - ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 7) ((3/2) * ((1945910/1000000 : ℝ))) ((-9753/10000) : ℝ) ((-22089/100000) : ℝ)
      (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 7 - (3/2) * ((1945910/1000000 : ℝ)) = (3/2) * (Real.log 7 - ((1945910/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 7 : ℝ) : ℂ) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 7)
    rw [show ((↑(-((3/2) * Real.log 7)) : ℂ)) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((29399/250000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 7)) : ℝ)) : ℂ))) (b0 := (((29399/250000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((11430085301398578876296618604188440802494099039922475728238841324551944806035368695784047087857169477091/951035904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((1862137/500000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ) * (((29399/250000) : ℝ) : ℂ)
      * ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I) = ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((29399/250000) : ℝ) : ℂ)‖ = ((29399/250000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_8 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((8 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 8 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 8 : ℝ)) : ℂ) + (((3/2) * Real.log 8 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 8 - ((2079442/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_8_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 8) ((2079442/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) - (((101531/1000000) : ℝ) : ℂ)‖ ≤ ((16115728829846159611190787482480095644956651301908084438219947409405870617724116595010475392340595215974527784227171/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 8) ((2079442/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((101531/1000000) : ℝ)| ≤ ((7790392346159611190787482480095644956651301908084438219947409405870617724116595010475392340595215974527784227171/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((2079442/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((101531/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))) ((101531/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((7790392346159611190787482480095644956651301908084438219947409405870617724116595010475392340595215974527784227171/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 8)) - ((101531/1000000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 8)) - Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((101531/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 8)) - ((101531/1000000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 8)) - Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((101531/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 8)) - Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((101531/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_8
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) - ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 8) ((3/2) * ((2079442/1000000 : ℝ))) ((-124969/125000) : ℝ) ((-22427/1000000) : ℝ)
      (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 8 - (3/2) * ((2079442/1000000 : ℝ)) = (3/2) * (Real.log 8 - ((2079442/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 8 : ℝ) : ℂ) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 8)
    rw [show ((↑(-((3/2) * Real.log 8)) : ℂ)) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((101531/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 8)) : ℝ)) : ℂ))) (b0 := (((101531/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((16115728829846159611190787482480095644956651301908084438219947409405870617724116595010475392340595215974527784227171/145116562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((9778047/2500000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ) * (((101531/1000000) : ℝ) : ℂ)
      * ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I) = ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((101531/1000000) : ℝ) : ℂ)‖ = ((101531/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_9 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((9 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 9 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 9 : ℝ)) : ℂ) + (((3/2) * Real.log 9 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 9 - ((2197225/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_9_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 9) ((2197225/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) - (((89193/1000000) : ℝ) : ℂ)‖ ≤ ((45392763122692019642038899506047298008547616797262830150428986439889349084808859898295301012765411/408466810500179558400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 9) ((2197225/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((89193/1000000) : ℝ)| ≤ ((52947157172088659638899506047298008547616797262830150428986439889349084808859898295301012765411/408466810500179558400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((2197225/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((89193/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))) ((89193/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((52947157172088659638899506047298008547616797262830150428986439889349084808859898295301012765411/408466810500179558400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 9)) - ((89193/1000000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 9)) - Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((89193/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 9)) - ((89193/1000000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 9)) - Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((89193/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 9)) - Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((89193/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_9
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) - ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 9) ((3/2) * ((2197225/1000000 : ℝ))) ((-988137/1000000) : ℝ) ((38409/250000) : ℝ)
      (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 9 - (3/2) * ((2197225/1000000 : ℝ)) = (3/2) * (Real.log 9 - ((2197225/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 9 : ℝ) : ℂ) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 9)
    rw [show ((↑(-((3/2) * Real.log 9)) : ℂ)) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((89193/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 9)) : ℝ)) : ℂ))) (b0 := (((89193/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((45392763122692019642038899506047298008547616797262830150428986439889349084808859898295301012765411/408466810500179558400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((815223/200000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ) * (((89193/1000000) : ℝ) : ℂ)
      * ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I) = ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((89193/1000000) : ℝ) : ℂ)‖ = ((89193/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_2_10 :
    ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) * ((((Real.exp (-((((11/10) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((10 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 10 : ℝ) : ℂ) * ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((11/10) : ℝ)) * Real.log 10 : ℝ)) : ℂ) + (((3/2) * Real.log 10 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have hw : ‖((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) - (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 10) ((2302585/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((11/10) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((79433/1000000) : ℝ) : ℂ)‖ ≤ ((6935399983958109607891870357196929726858060821504349896755324074942177642826443595442325154160580919568420131/62327089004544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((11/10) : ℝ)) (Real.log 10) ((2302585/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((79433/1000000) : ℝ)| ≤ ((17093104453725607891870357196929726858060821504349896755324074942177642826443595442325154160580919568420131/62327089004544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((11/10) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((79433/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))) ((79433/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((17093104453725607891870357196929726858060821504349896755324074942177642826443595442325154160580919568420131/62327089004544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((11/10) : ℝ)) * Real.log 10)) - ((79433/1000000) : ℝ)|
        ≤ |Real.exp (-((((11/10) : ℝ)) * Real.log 10)) - Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ))))|
          + |Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((79433/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((11/10) : ℝ)) * Real.log 10)) - ((79433/1000000) : ℝ)
          = (Real.exp (-((((11/10) : ℝ)) * Real.log 10)) - Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))))
            + (Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((79433/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((11/10) : ℝ)) * Real.log 10)) - Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((11/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((79433/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_10
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((79433/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ))) (a0 := (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((11/10) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((79433/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((6935399983958109607891870357196929726858060821504349896755324074942177642826443595442325154160580919568420131/62327089004544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((4223619/1000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ) * (((79433/1000000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((79433/1000000) : ℝ) : ℂ)‖ = ((79433/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_1 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := by
  have hlog1 : Complex.log ((1:ℕ):ℂ) = 0 := by
    rw [← Complex.natCast_log]
    simp
  have hpow1 : ((1:ℕ):ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [hlog1, hpow1]
  norm_num

private theorem tb_3_2 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2742967375061064416619498384264777507049530733481163477694796723799776742822426604587926788155673007309369181892753333954926191/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 2 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 2 : ℝ)) : ℂ) + (((3/2) * Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 2 - ((693147/1000000 : ℝ))| ≤ ((1/1000000) : ℝ) := log_2_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/10000000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 2) ((693147/1000000 : ℝ)) (17/10) (((1/1000000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) - (((721/1600) : ℝ) : ℂ)‖ ≤ ((31742492709495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 2) ((693147/1000000 : ℝ)) (((1/1000000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((721/1600) : ℝ)| ≤ ((37495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((693147/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((693147/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((721/1600) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))) ((721/1600) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((693147/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((37495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 2)) - ((721/1600) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 2)) - Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((721/1600) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 2)) - ((721/1600) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 2)) - Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((721/1600) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 2)) - Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((693147/1000000 : ℝ)))) - ((721/1600) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_2
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) - ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 2) ((3/2) * ((693147/1000000 : ℝ))) ((506461/1000000) : ℝ) ((-862263/1000000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/1000000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 2 - (3/2) * ((693147/1000000 : ℝ)) = (3/2) * (Real.log 2 - ((693147/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 2 : ℝ) : ℂ) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 2)
    rw [show ((↑(-((3/2) * Real.log 2)) : ℂ)) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((721/1600) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 2)) : ℝ)) : ℂ))) (b0 := (((721/1600) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/10000000) : ℝ)) (β := ((31742492709495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/14763950080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((38714969/20000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ) * (((721/1600) : ℝ) : ℂ)
      * ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I) = ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((721/1600) : ℝ) : ℂ)‖ = ((721/1600) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_3 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3257047610340980943353255694499195526056827975336031434861071316413975800710906763112731639194918627455600211556377969/55859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((3 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 3 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 3 : ℝ)) : ℂ) + (((3/2) * Real.log 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 3 - ((1098612/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_3_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 3) ((1098612/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) - (((28269/100000) : ℝ) : ℂ)‖ ≤ ((27371102569975971957368858409285644330596770490793764835403149614280864143011051211178184204850281287208506965289/2189687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 3) ((1098612/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((28269/100000) : ℝ)| ≤ ((8819975971957368858409285644330596770490793764835403149614280864143011051211178184204850281287208506965289/2189687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((1098612/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((28269/100000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))) ((28269/100000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((8819975971957368858409285644330596770490793764835403149614280864143011051211178184204850281287208506965289/2189687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 3)) - ((28269/100000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 3)) - Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((28269/100000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 3)) - ((28269/100000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 3)) - Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((28269/100000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 3)) - Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((28269/100000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_3
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) - ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 3) ((3/2) * ((1098612/1000000 : ℝ))) ((-15409/200000) : ℝ) ((-249257/250000) : ℝ)
      (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 3 - (3/2) * ((1098612/1000000 : ℝ)) = (3/2) * (Real.log 3 - ((1098612/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 3 : ℝ) : ℂ) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 3)
    rw [show ((↑(-((3/2) * Real.log 3)) : ℂ)) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((28269/100000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 3)) : ℝ)) : ℂ))) (b0 := (((28269/100000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((27371102569975971957368858409285644330596770490793764835403149614280864143011051211178184204850281287208506965289/2189687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((12415631/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ) * (((28269/100000) : ℝ) : ℂ)
      * ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I) = ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((28269/100000) : ℝ) : ℂ)‖ = ((28269/100000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_4 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 4 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 4 : ℝ)) : ℂ) + (((3/2) * Real.log 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 4 - ((1386294/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_4_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 4) ((1386294/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) - (((203063/1000000) : ℝ) : ℂ)‖ ≤ ((26132517495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 4) ((1386294/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((203063/1000000) : ℝ)| ≤ ((37495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((1386294/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((203063/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))) ((203063/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((37495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 4)) - ((203063/1000000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 4)) - Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((203063/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 4)) - ((203063/1000000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 4)) - Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((203063/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 4)) - Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((203063/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_4
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) - ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 4) ((3/2) * ((1386294/1000000 : ℝ))) ((-243497/500000) : ℝ) ((-174681/200000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 4 - (3/2) * ((1386294/1000000 : ℝ)) = (3/2) * (Real.log 4 - ((1386294/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 4 : ℝ) : ℂ) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 4)
    rw [show ((↑(-((3/2) * Real.log 4)) : ℂ)) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((203063/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 4)) : ℝ)) : ℂ))) (b0 := (((203063/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((26132517495917266758805240555557219651264486918523676273099818087182772208482459024440124792870792951952413411690397/225280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((28714969/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ) * (((203063/1000000) : ℝ) : ℂ)
      * ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I) = ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((203063/1000000) : ℝ) : ℂ)‖ = ((203063/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_5 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((5 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 5 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 5 : ℝ)) : ℂ) + (((3/2) * Real.log 5 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 5 - ((1609438/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_5_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 5) ((1609438/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) - (((157103/1000000) : ℝ) : ℂ)‖ ≤ ((1307864018269234410043247552829259221075694169464309350737090921647209365186711705850942487156309301337198054307955322241/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 5) ((1609438/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((157103/1000000) : ℝ)| ≤ ((189650269234410043247552829259221075694169464309350737090921647209365186711705850942487156309301337198054307955322241/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((1609438/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((157103/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))) ((157103/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((189650269234410043247552829259221075694169464309350737090921647209365186711705850942487156309301337198054307955322241/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 5)) - ((157103/1000000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 5)) - Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((157103/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 5)) - ((157103/1000000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 5)) - Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((157103/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 5)) - Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((157103/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_5
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) - ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 5) ((3/2) * ((1609438/1000000 : ℝ))) ((-373441/500000) : ℝ) ((-664957/1000000) : ℝ)
      (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 5 - (3/2) * ((1609438/1000000 : ℝ)) = (3/2) * (Real.log 5 - ((1609438/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 5 : ℝ) : ℂ) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 5)
    rw [show ((↑(-((3/2) * Real.log 5)) : ℂ)) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((157103/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 5)) : ℝ)) : ℂ))) (b0 := (((157103/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((1307864018269234410043247552829259221075694169464309350737090921647209365186711705850942487156309301337198054307955322241/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((31727413/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ) * (((157103/1000000) : ℝ) : ℂ)
      * ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I) = ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((157103/1000000) : ℝ) : ℂ)‖ = ((157103/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_6 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((6 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 6 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 6 : ℝ)) : ℂ) + (((3/2) * Real.log 6 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 6 - ((1791759/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_6_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 6) ((1791759/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) - (((127387/1000000) : ℝ) : ℂ)‖ ≤ ((1091032726662329028317926624805811817718486963721157635578949196728234650642797536528390766854202104996250866147695729704169/9404636200960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 6) ((1791759/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((127387/1000000) : ℝ)| ≤ ((94927350969028317926624805811817718486963721157635578949196728234650642797536528390766854202104996250866147695729704169/9404636200960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((1791759/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((127387/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))) ((127387/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((94927350969028317926624805811817718486963721157635578949196728234650642797536528390766854202104996250866147695729704169/9404636200960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 6)) - ((127387/1000000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 6)) - Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((127387/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 6)) - ((127387/1000000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 6)) - Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((127387/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 6)) - Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((127387/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_6
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) - ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 6) ((3/2) * ((1791759/1000000 : ℝ))) ((-5617/6250) : ℝ) ((-438523/1000000) : ℝ)
      (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 6 - (3/2) * ((1791759/1000000 : ℝ)) = (3/2) * (Real.log 6 - ((1791759/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 6 : ℝ) : ℂ) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 6)
    rw [show ((↑(-((3/2) * Real.log 6)) : ℂ)) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((127387/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 6)) : ℝ)) : ℂ))) (b0 := (((127387/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((1091032726662329028317926624805811817718486963721157635578949196728234650642797536528390766854202104996250866147695729704169/9404636200960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((68377493/20000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ) * (((127387/1000000) : ℝ) : ℂ)
      * ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I) = ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((127387/1000000) : ℝ) : ℂ)‖ = ((127387/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_7 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((7 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 7 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 7 : ℝ)) : ℂ) + (((3/2) * Real.log 7 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 7 - ((1945910/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_7_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 7) ((1945910/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) - (((106693/1000000) : ℝ) : ℂ)‖ ≤ ((8595893208946806501565978472403702904465435899429254290951056040142229833077563815040077539900771689473116801/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 7) ((1945910/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((106693/1000000) : ℝ)| ≤ ((25918470822006501565978472403702904465435899429254290951056040142229833077563815040077539900771689473116801/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((1945910/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((106693/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))) ((106693/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((25918470822006501565978472403702904465435899429254290951056040142229833077563815040077539900771689473116801/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 7)) - ((106693/1000000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 7)) - Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((106693/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 7)) - ((106693/1000000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 7)) - Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((106693/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 7)) - Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((106693/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_7
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) - ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 7) ((3/2) * ((1945910/1000000 : ℝ))) ((-9753/10000) : ℝ) ((-22089/100000) : ℝ)
      (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 7 - (3/2) * ((1945910/1000000 : ℝ)) = (3/2) * (Real.log 7 - ((1945910/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 7 : ℝ) : ℂ) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 7)
    rw [show ((↑(-((3/2) * Real.log 7)) : ℂ)) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((106693/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 7)) : ℝ)) : ℂ))) (b0 := (((106693/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((8595893208946806501565978472403702904465435899429254290951056040142229833077563815040077539900771689473116801/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((7253957/2000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ) * (((106693/1000000) : ℝ) : ℂ)
      * ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I) = ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((106693/1000000) : ℝ) : ℂ)‖ = ((106693/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_8 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((8 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 8 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 8 : ℝ)) : ℂ) + (((3/2) * Real.log 8 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 8 - ((2079442/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_8_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 8) ((2079442/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) - (((18301/200000) : ℝ) : ℂ)‖ ≤ ((12146655195828989034026812352499370341649242292723719250093794017409088340145769750635502399421153849284036443677927911681/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 8) ((2079442/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((18301/200000) : ℝ)| ≤ ((11437060788989034026812352499370341649242292723719250093794017409088340145769750635502399421153849284036443677927911681/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((2079442/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((18301/200000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))) ((18301/200000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((11437060788989034026812352499370341649242292723719250093794017409088340145769750635502399421153849284036443677927911681/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 8)) - ((18301/200000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 8)) - Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((18301/200000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 8)) - ((18301/200000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 8)) - Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((18301/200000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 8)) - Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((18301/200000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_8
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) - ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 8) ((3/2) * ((2079442/1000000 : ℝ))) ((-124969/125000) : ℝ) ((-22427/1000000) : ℝ)
      (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 8 - (3/2) * ((2079442/1000000 : ℝ)) = (3/2) * (Real.log 8 - ((2079442/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 8 : ℝ) : ℂ) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 8)
    rw [show ((↑(-((3/2) * Real.log 8)) : ℂ)) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((18301/200000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 8)) : ℝ)) : ℂ))) (b0 := (((18301/200000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((12146655195828989034026812352499370341649242292723719250093794017409088340145769750635502399421153849284036443677927911681/104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((38072467/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ) * (((18301/200000) : ℝ) : ℂ)
      * ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I) = ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((18301/200000) : ℝ) : ℂ)‖ = ((18301/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_9 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((9 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 9 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 9 : ℝ)) : ℂ) + (((3/2) * Real.log 9 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 9 - ((2197225/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_9_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 9) ((2197225/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) - (((39957/500000) : ℝ) : ℂ)‖ ≤ ((34235334044227709458805190627724803235262341388070022775172222021243631922184423036505079025042877864321/294462089822337442932326400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 9) ((2197225/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((39957/500000) : ℝ)| ≤ ((77731624836566078655328227724803235262341388070022775172222021243631922184423036505079025042877864321/294462089822337442932326400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((2197225/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((39957/500000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))) ((39957/500000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((77731624836566078655328227724803235262341388070022775172222021243631922184423036505079025042877864321/294462089822337442932326400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 9)) - ((39957/500000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 9)) - Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((39957/500000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 9)) - ((39957/500000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 9)) - Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((39957/500000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 9)) - Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((39957/500000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_9
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) - ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 9) ((3/2) * ((2197225/1000000 : ℝ))) ((-988137/1000000) : ℝ) ((38409/250000) : ℝ)
      (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 9 - (3/2) * ((2197225/1000000 : ℝ)) = (3/2) * (Real.log 9 - ((2197225/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 9 : ℝ) : ℂ) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 9)
    rw [show ((↑(-((3/2) * Real.log 9)) : ℂ)) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((39957/500000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 9)) : ℝ)) : ℂ))) (b0 := (((39957/500000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((34235334044227709458805190627724803235262341388070022775172222021243631922184423036505079025042877864321/294462089822337442932326400000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((3173003/800000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ) * (((39957/500000) : ℝ) : ℂ)
      * ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I) = ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((39957/500000) : ℝ) : ℂ)‖ = ((39957/500000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_3_10 :
    ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) * ((((Real.exp (-((((23/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((10 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 10 : ℝ) : ℂ) * ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((23/20) : ℝ)) * Real.log 10 : ℝ)) : ℂ) + (((3/2) * Real.log 10 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have hw : ‖((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) - (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 10) ((2302585/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((23/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((35397/500000) : ℝ) : ℂ)‖ ≤ ((5237130857442600048644065714274773275357032985749141446794200939049876749920221893045643303759393935142687570162241/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((23/20) : ℝ)) (Real.log 10) ((2302585/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((35397/500000) : ℝ)| ≤ ((25094355460308883460065714274773275357032985749141446794200939049876749920221893045643303759393935142687570162241/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((23/20) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((35397/500000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ((35397/500000) : ℝ) hy hyb hSA
      have hR : |(-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((25094355460308883460065714274773275357032985749141446794200939049876749920221893045643303759393935142687570162241/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((23/20) : ℝ)) * Real.log 10)) - ((35397/500000) : ℝ)|
        ≤ |Real.exp (-((((23/20) : ℝ)) * Real.log 10)) - Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ))))|
          + |Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((35397/500000) : ℝ)| := by
      have hsub : Real.exp (-((((23/20) : ℝ)) * Real.log 10)) - ((35397/500000) : ℝ)
          = (Real.exp (-((((23/20) : ℝ)) * Real.log 10)) - Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))))
            + (Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((35397/500000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((23/20) : ℝ)) * Real.log 10)) - Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((23/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((35397/500000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_10
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((35397/500000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ))) (a0 := (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((23/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((35397/500000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((5237130857442600048644065714274773275357032985749141446794200939049876749920221893045643303759393935142687570162241/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((16433959/4000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ) * (((35397/500000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((35397/500000) : ℝ) : ℂ)‖ = ((35397/500000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_1 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := by
  have hlog1 : Complex.log ((1:ℕ):ℂ) = 0 := by
    rw [← Complex.natCast_log]
    simp
  have hpow1 : ((1:ℕ):ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [hlog1, hpow1]
  norm_num

private theorem tb_4_2 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((653121619104233203069232964930790672926854482063872069865467249236160637670854578428305305124241269729045862408841276190297/72089600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 2 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 2 : ℝ)) : ℂ) + (((3/2) * Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 2 - ((693147/1000000 : ℝ))| ≤ ((1/1000000) : ℝ) := log_2_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/10000000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 2) ((693147/1000000 : ℝ)) (17/10) (((1/1000000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 2)) : ℝ)) : ℂ)) - (((17411/40000) : ℝ) : ℂ)‖ ≤ ((115394592548351884455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/52452087402343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 2) ((693147/1000000 : ℝ)) (((1/1000000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))) - ((17411/40000) : ℝ)| ≤ ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/52452087402343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((693147/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((693147/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((17411/40000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))) ((17411/40000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((693147/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/52452087402343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 2)) - ((17411/40000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 2)) - Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))) - ((17411/40000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 2)) - ((17411/40000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 2)) - Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))) - ((17411/40000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 2)) - Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((693147/1000000 : ℝ)))) - ((17411/40000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_2
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I) - ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 2) ((3/2) * ((693147/1000000 : ℝ))) ((506461/1000000) : ℝ) ((-862263/1000000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/1476395008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/1000000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 2 - (3/2) * ((693147/1000000 : ℝ)) = (3/2) * (Real.log 2 - ((693147/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 2 : ℝ) : ℂ) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 2)
    rw [show ((↑(-((3/2) * Real.log 2)) : ℂ)) = -((3/2) * ((Real.log 2 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((17411/40000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 2 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 2)) : ℝ)) : ℂ))) (b0 := (((17411/40000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 2 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/10000000) : ℝ)) (β := ((115394592548351884455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/52452087402343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3690987783195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/738197504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((19010911/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((693147/1000000 : ℝ)) : ℝ) : ℂ) * (((17411/40000) : ℝ) : ℂ)
      * ((((506461/1000000) : ℝ) : ℂ) + (((-862263/1000000) : ℝ) : ℂ) * Complex.I) = ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((17411/40000) : ℝ) : ℂ)‖ = ((17411/40000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_3 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((152111848446609761239566881207490725195532509762430959599129585364321987208147697785128548689702602746542240654083797/2672958374023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((3 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 3 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 3 : ℝ)) : ℂ) + (((3/2) * Real.log 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 3 - ((1098612/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_3_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 3) ((1098612/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 3)) : ℝ)) : ℂ)) - (((267581/1000000) : ℝ) : ℂ)‖ ≤ ((101131387446315056775743276930780883679227131656854298095556293544354583499443543881541423477847529/7779332733548471878748387098312377929687500000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 3) ((1098612/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((267581/1000000) : ℝ)| ≤ ((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/7779332733548471878748387098312377929687500000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((1098612/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((267581/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))) ((267581/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/7779332733548471878748387098312377929687500000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 3)) - ((267581/1000000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 3)) - Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((267581/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 3)) - ((267581/1000000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 3)) - Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((267581/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 3)) - Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((1098612/1000000 : ℝ)))) - ((267581/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_3
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I) - ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 3) ((3/2) * ((1098612/1000000 : ℝ))) ((-15409/200000) : ℝ) ((-249257/250000) : ℝ)
      (((61910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 3 - (3/2) * ((1098612/1000000 : ℝ)) = (3/2) * (Real.log 3 - ((1098612/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 3 : ℝ) : ℂ) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 3)
    rw [show ((↑(-((3/2) * Real.log 3)) : ℂ)) = -((3/2) * ((Real.log 3 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((267581/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 3 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 3)) : ℝ)) : ℂ))) (b0 := (((267581/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 3 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((101131387446315056775743276930780883679227131656854298095556293544354583499443543881541423477847529/7779332733548471878748387098312377929687500000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3503561910184922352014244652719970593289631656854298095556293544354583499443543881541423477847529/109484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((6070489/2500000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1098612/1000000 : ℝ)) : ℝ) : ℂ) * (((267581/1000000) : ℝ) : ℂ)
      * ((((-15409/200000) : ℝ) : ℂ) + (((-249257/250000) : ℝ) : ℂ) * Complex.I) = ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((267581/1000000) : ℝ) : ℂ)‖ = ((267581/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_4 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 4 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 4 : ℝ)) : ℂ) + (((3/2) * Real.log 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 4 - ((1386294/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_4_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 4) ((1386294/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 4)) : ℝ)) : ℂ)) - (((37893/200000) : ℝ) : ℂ)‖ ≤ ((96843259040415853895024542444170750762140843885678729955374809458462211186052110755617285421835181917/800355337560176849365234375000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 4) ((1386294/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((37893/200000) : ℝ)| ≤ ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/800355337560176849365234375000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((1386294/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((37893/200000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))) ((37893/200000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/800355337560176849365234375000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 4)) - ((37893/200000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 4)) - Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((37893/200000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 4)) - ((37893/200000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 4)) - Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((37893/200000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 4)) - Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((1386294/1000000 : ℝ)))) - ((37893/200000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_4
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I) - ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 4) ((3/2) * ((1386294/1000000 : ℝ))) ((-243497/500000) : ℝ) ((-174681/200000) : ℝ)
      (((263195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/22528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 4 - (3/2) * ((1386294/1000000 : ℝ)) = (3/2) * (Real.log 4 - ((1386294/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 4 : ℝ) : ℂ) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 4)
    rw [show ((↑(-((3/2) * Real.log 4)) : ℂ)) = -((3/2) * ((Real.log 4 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((37893/200000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 4 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 4)) : ℝ)) : ℂ))) (b0 := (((37893/200000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 4 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((96843259040415853895024542444170750762140843885678729955374809458462211186052110755617285421835181917/800355337560176849365234375000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((3401991195634455121831183069170750762140843885678729955374809458462211186052110755617285421835181917/11264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((14010911/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1386294/1000000 : ℝ)) : ℝ) : ℂ) * (((37893/200000) : ℝ) : ℂ)
      * ((((-243497/500000) : ℝ) : ℂ) + (((-174681/200000) : ℝ) : ℂ) * Complex.I) = ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((37893/200000) : ℝ) : ℂ)‖ = ((37893/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_5 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((5 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 5 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 5 : ℝ)) : ℂ) + (((3/2) * Real.log 5 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 5 - ((1609438/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_5_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 5) ((1609438/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 5)) : ℝ)) : ℂ)) - (((36239/250000) : ℝ) : ℂ)‖ ≤ ((6629568633844959174817288179888726612630823657830725081666079045018947218467652060426744548432311750569/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 5) ((1609438/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((36239/250000) : ℝ)| ≤ ((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((1609438/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((36239/250000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))) ((36239/250000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 5)) - ((36239/250000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 5)) - Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((36239/250000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 5)) - ((36239/250000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 5)) - Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((36239/250000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 5)) - Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((1609438/1000000 : ℝ)))) - ((36239/250000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_5
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I) - ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 5) ((3/2) * ((1609438/1000000 : ℝ))) ((-373441/500000) : ℝ) ((-664957/1000000) : ℝ)
      (((1826083509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 5 - (3/2) * ((1609438/1000000 : ℝ)) = (3/2) * (Real.log 5 - ((1609438/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 5 : ℝ) : ℂ) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 5)
    rw [show ((↑(-((3/2) * Real.log 5)) : ℂ)) = -((3/2) * ((Real.log 5 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((36239/250000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 5 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 5)) : ℝ)) : ℂ))) (b0 := (((36239/250000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 5 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((6629568633844959174817288179888726612630823657830725081666079045018947218467652060426744548432311750569/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((231431459509134685223782320513726612630823657830725081666079045018947218467652060426744548432311750569/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((15461347/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1609438/1000000 : ℝ)) : ℝ) : ℂ) * (((36239/250000) : ℝ) : ℂ)
      * ((((-373441/500000) : ℝ) : ℂ) + (((-664957/1000000) : ℝ) : ℂ) * Complex.I) = ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((36239/250000) : ℝ) : ℂ)‖ = ((36239/250000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_6 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((6 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 6 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 6 : ℝ)) : ℂ) + (((3/2) * Real.log 6 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 6 - ((1791759/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_6_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 6) ((1791759/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 6)) : ℝ)) : ℂ)) - (((116471/1000000) : ℝ) : ℂ)‖ ≤ ((4043515865638245740986328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/33411979675292968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 6) ((1791759/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((116471/1000000) : ℝ)| ≤ ((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/33411979675292968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((1791759/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((116471/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))) ((116471/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/33411979675292968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 6)) - ((116471/1000000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 6)) - Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((116471/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 6)) - ((116471/1000000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 6)) - Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((116471/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 6)) - Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((1791759/1000000 : ℝ)))) - ((116471/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_6
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I) - ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 6) ((3/2) * ((1791759/1000000 : ℝ))) ((-5617/6250) : ℝ) ((-438523/1000000) : ℝ)
      (((666324927796522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/940463620096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 6 - (3/2) * ((1791759/1000000 : ℝ)) = (3/2) * (Real.log 6 - ((1791759/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 6 : ℝ) : ℂ) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 6)
    rw [show ((↑(-((3/2) * Real.log 6)) : ℂ)) = -((3/2) * ((Real.log 6 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((116471/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 6 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 6)) : ℝ)) : ℂ))) (b0 := (((116471/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 6 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((4043515865638245740986328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/33411979675292968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((142676331562292522236328662819486517487795584681511330409931031180569966504519674824547777423608867911927209/470231810048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((33292867/10000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1791759/1000000 : ℝ)) : ℝ) : ℂ) * (((116471/1000000) : ℝ) : ℂ)
      * ((((-5617/6250) : ℝ) : ℂ) + (((-438523/1000000) : ℝ) : ℂ) * Complex.I) = ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((116471/1000000) : ℝ) : ℂ)‖ = ((116471/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_7 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((7 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 7 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 7 : ℝ)) : ℂ) + (((3/2) * Real.log 7 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 7 - ((1945910/1000000 : ℝ))| ≤ ((1/100000) : ℝ) := log_7_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/1000000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 7) ((1945910/1000000 : ℝ)) (17/10) (((1/100000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 7)) : ℝ)) : ℂ)) - (((48401/500000) : ℝ) : ℂ)‖ ≤ ((43685134479329172111860796101131599822419505287140573400936015802894312776726400455666365609/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 7) ((1945910/1000000 : ℝ)) (((1/100000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((48401/500000) : ℝ)| ≤ ((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((1945910/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((48401/500000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))) ((48401/500000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 7)) - ((48401/500000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 7)) - Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((48401/500000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 7)) - ((48401/500000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 7)) - Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((48401/500000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 7)) - Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((1945910/1000000 : ℝ)))) - ((48401/500000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_7
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I) - ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 7) ((3/2) * ((1945910/1000000 : ℝ))) ((-9753/10000) : ℝ) ((-22089/100000) : ℝ)
      (((249560901448312736860796101131599822419505287140573400936015802894312776726400455666365609/94046362009600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/100000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 7 - (3/2) * ((1945910/1000000 : ℝ)) = (3/2) * (Real.log 7 - ((1945910/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 7 : ℝ) : ℂ) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 7)
    rw [show ((↑(-((3/2) * Real.log 7)) : ℂ)) = -((3/2) * ((Real.log 7 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((48401/500000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 7 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 7)) : ℝ)) : ℂ))) (b0 := (((48401/500000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 7 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/1000000) : ℝ)) (β := ((43685134479329172111860796101131599822419505287140573400936015802894312776726400455666365609/3341197967529296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1754302693601912736860796101131599822419505287140573400936015802894312776726400455666365609/47023181004800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((3529683/1000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((1945910/1000000 : ℝ)) : ℝ) : ℂ) * (((48401/500000) : ℝ) : ℂ)
      * ((((-9753/10000) : ℝ) : ℂ) + (((-22089/100000) : ℝ) : ℂ) * Complex.I) = ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((48401/500000) : ℝ) : ℂ)‖ = ((48401/500000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_8 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((8 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 8 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 8 : ℝ)) : ℂ) + (((3/2) * Real.log 8 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 8 - ((2079442/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_8_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 8) ((2079442/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 8)) : ℝ)) : ℂ)) - (((82469/1000000) : ℝ) : ℂ)‖ ≤ ((61799112257426301510969279409510965622563404367222400571673891505867682487620465032780681681107820191529/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 8) ((2079442/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((82469/1000000) : ℝ)| ≤ ((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((2079442/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((82469/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))) ((82469/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 8)) - ((82469/1000000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 8)) - Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((82469/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 8)) - ((82469/1000000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 8)) - Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((82469/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 8)) - Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((2079442/1000000 : ℝ)))) - ((82469/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_8
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I) - ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 8) ((3/2) * ((2079442/1000000 : ℝ))) ((-124969/125000) : ℝ) ((-22427/1000000) : ℝ)
      (((110123904300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/14350336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 8 - (3/2) * ((2079442/1000000 : ℝ)) = (3/2) * (Real.log 8 - ((2079442/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 8 : ℝ) : ℂ) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 8)
    rw [show ((↑(-((3/2) * Real.log 8)) : ℂ)) = -((3/2) * ((Real.log 8 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((82469/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 8 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 8)) : ℝ)) : ℂ))) (b0 := (((82469/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 8 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((61799112257426301510969279409510965622563404367222400571673891505867682487620465032780681681107820191529/509826350025832653045654296875000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((2277024640300550492445109487635965622563404367222400571673891505867682487620465032780681681107820191529/7175168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((18516373/5000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2079442/1000000 : ℝ)) : ℝ) : ℂ) * (((82469/1000000) : ℝ) : ℂ)
      * ((((-124969/125000) : ℝ) : ℂ) + (((-22427/1000000) : ℝ) : ℂ) * Complex.I) = ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((82469/1000000) : ℝ) : ℂ)‖ = ((82469/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_9 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((9 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 9 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 9 : ℝ)) : ℂ) + (((3/2) * Real.log 9 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 9 - ((2197225/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_9_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 9) ((2197225/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 9)) : ℝ)) : ℂ)) - (((71599/1000000) : ℝ) : ℂ)‖ ≤ ((174387519260652874595948706478182485094857957947053935850089615491791619082064570981289/1435033600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 9) ((2197225/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((71599/1000000) : ℝ)| ≤ ((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/1435033600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((2197225/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((71599/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))) ((71599/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/1435033600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 9)) - ((71599/1000000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 9)) - Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((71599/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 9)) - ((71599/1000000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 9)) - Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((71599/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 9)) - Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((2197225/1000000 : ℝ)))) - ((71599/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_9
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I) - ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 9) ((3/2) * ((2197225/1000000 : ℝ))) ((-988137/1000000) : ℝ) ((38409/250000) : ℝ)
      (((748453660652874595948706478182485094857957947053935850089615491791619082064570981289/40392604913900883804160000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 9 - (3/2) * ((2197225/1000000 : ℝ)) = (3/2) * (Real.log 9 - ((2197225/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 9 : ℝ) : ℂ) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 9)
    rw [show ((↑(-((3/2) * Real.log 9)) : ℂ)) = -((3/2) * ((Real.log 9 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((71599/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 9 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 9)) : ℝ)) : ℂ))) (b0 := (((71599/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 9 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((174387519260652874595948706478182485094857957947053935850089615491791619082064570981289/1435033600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((6847737002651908050376866478182485094857957947053935850089615491791619082064570981289/20196302456950441902080000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((1542557/400000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2197225/1000000 : ℝ)) : ℝ) : ℂ) * (((71599/1000000) : ℝ) : ℂ)
      * ((((-988137/1000000) : ℝ) : ℂ) + (((38409/250000) : ℝ) : ℂ) * Complex.I) = ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((71599/1000000) : ℝ) : ℂ)‖ = ((71599/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem tb_4_10 :
    ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hgoal : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) * ((((Real.exp (-((((6/5) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((10 : ℕ) : ℂ) ≠ 0)]
    rw [← Complex.natCast_log]
    simp only [Nat.cast_ofNat]
    have hz : ((Real.log 10 : ℝ) : ℂ) * ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)
        = ((((((6/5) : ℝ)) * Real.log 10 : ℝ)) : ℂ) + (((3/2) * Real.log 10 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have hw : ‖((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)‖ ≤ (17/10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero]
    norm_num
  have ha : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ)) - (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ)‖ ≤ ((17/100000) : ℝ) := by
    have hb0 := ha_bound ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) (Real.log 10) ((2302585/1000000 : ℝ)) (17/10) (((1/10000) : ℝ)) hw hL
    refine hb0.trans ?_
    norm_num
  have hb : ‖((((Real.exp (-((((6/5) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((12619/200000) : ℝ) : ℂ)‖ ≤ ((26736844500722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((6/5) : ℝ)) (Real.log 10) ((2302585/1000000 : ℝ)) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((12619/200000) : ℝ)| ≤ ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((6/5) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((12619/200000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))) ((12619/200000) : ℝ) hy hyb hSA
      have hR : |(-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((6/5) : ℝ)) * Real.log 10)) - ((12619/200000) : ℝ)|
        ≤ |Real.exp (-((((6/5) : ℝ)) * Real.log 10)) - Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ))))|
          + |Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((12619/200000) : ℝ)| := by
      have hsub : Real.exp (-((((6/5) : ℝ)) * Real.log 10)) - ((12619/200000) : ℝ)
          = (Real.exp (-((((6/5) : ℝ)) * Real.log 10)) - Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))))
            + (Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((12619/200000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((6/5) : ℝ)) * Real.log 10)) - Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((6/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((12619/200000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  obtain ⟨hcS, hsS⟩ := cs_10
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((12619/200000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * ((Real.log 10 : ℝ) : ℂ))) (a0 := (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ))
    (b := ((((Real.exp (-((((6/5) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((12619/200000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((17/100000) : ℝ)) (β := ((26736844500722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/218968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((7986721/2000000) : ℝ))
    ha (by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.one_re, Complex.one_im, neg_zero, add_zero, sub_zero, zero_mul]
      norm_num)
    hb hp hp1 hbd
  have hT : (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * (((2302585/1000000 : ℝ)) : ℝ) : ℂ) * (((12619/200000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((12619/200000) : ℝ) : ℂ)‖ = ((12619/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


private theorem bb_0 :
    ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((602918710134127980261396992977371106387583177679477071026605368873732844534430633122811394643119304173/616342238066114560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hL10 : Complex.log (10 : ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 10) (by norm_num : (0:ℝ) ≤ 10)
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num]
    exact h.symm
  have hgoal : ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = ((Real.log 10 : ℝ) : ℂ) * ((((Real.exp (-((((0) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (10:ℂ) ≠ 0), hL10]
    rw [show ((Real.log 10 : ℝ) : ℂ) * (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = ((-((((0) : ℝ)) * Real.log 10) : ℝ) : ℂ) + ((-((3/2) * Real.log 10) : ℝ) : ℂ) * Complex.I from by
      push_cast
      ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have ha : ‖(((Real.log 10 : ℝ) : ℂ)) - (((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((1/10000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hL
  have hM : ‖(((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((460517/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hb : ‖((((Real.exp (-((((0) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((1) : ℝ) : ℂ)‖ ≤ ((1/1000000) : ℝ) := by
    have h0 : Real.exp (-((((0) : ℝ)) * Real.log 10)) = 1 := by simp
    rw [h0]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    obtain ⟨hcS, hsS⟩ := cs_10
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((1) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (((Real.log 10 : ℝ) : ℂ))) (a0 := (((2302585/1000000 : ℝ)) : ℂ))
    (b := ((((Real.exp (-((((0) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((1) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((1/10000) : ℝ)) (β := ((1/1000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((460517/200000) : ℝ))
    ha hM hb hp hp1 hbd
  have hT : (((2302585/1000000 : ℝ)) : ℂ) * (((1) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((1) : ℝ) : ℂ)‖ = ((1) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem bb_1 :
    ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((7940303788202043975771293966899344493048853287893562997886125834569975907200806949107974123460321125906366324107076122297/8986269831003950284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hL10 : Complex.log (10 : ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 10) (by norm_num : (0:ℝ) ≤ 10)
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num]
    exact h.symm
  have hgoal : ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = ((Real.log 10 : ℝ) : ℂ) * ((((Real.exp (-((((1/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (10:ℂ) ≠ 0), hL10]
    rw [show ((Real.log 10 : ℝ) : ℂ) * (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = ((-((((1/20) : ℝ)) * Real.log 10) : ℝ) : ℂ) + ((-((3/2) * Real.log 10) : ℝ) : ℂ) * Complex.I from by
      push_cast
      ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have ha : ‖(((Real.log 10 : ℝ) : ℂ)) - (((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((1/10000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hL
  have hM : ‖(((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((460517/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hb : ‖((((Real.exp (-((((1/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((891251/1000000) : ℝ) : ℂ)‖ ≤ ((269588094930118508544004091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1/20) : ℝ)) (Real.log 10) (((2302585/1000000 : ℝ))) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((891251/1000000) : ℝ)| ≤ ((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((1/20) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((891251/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ((891251/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1/20) : ℝ)) * Real.log 10)) - ((891251/1000000) : ℝ)|
        ≤ |Real.exp (-((((1/20) : ℝ)) * Real.log 10)) - Real.exp (-((((1/20) : ℝ)) * (((2302585/1000000 : ℝ)))))|
          + |Real.exp (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((891251/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((1/20) : ℝ)) * Real.log 10)) - ((891251/1000000) : ℝ)
          = (Real.exp (-((((1/20) : ℝ)) * Real.log 10)) - Real.exp (-((((1/20) : ℝ)) * (((2302585/1000000 : ℝ))))))
            + (Real.exp (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((891251/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1/20) : ℝ)) * Real.log 10)) - Real.exp (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((1/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((891251/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    obtain ⟨hcS, hsS⟩ := cs_10
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((891251/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (((Real.log 10 : ℝ) : ℂ))) (a0 := (((2302585/1000000 : ℝ)) : ℂ))
    (b := ((((Real.exp (-((((1/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((891251/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((1/10000) : ℝ)) (β := ((269588094930118508544004091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/44931349155019751424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((460517/200000) : ℝ))
    ha hM hb hp hp1 hbd
  have hT : (((2302585/1000000 : ℝ)) : ℂ) * (((891251/1000000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((891251/1000000) : ℝ) : ℂ)‖ = ((891251/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem bb_2 :
    ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((439072581393920145573624783895741413499425098712214334707759644939638545041470994068811924723738128957123348060348563/548478383239987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hL10 : Complex.log (10 : ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 10) (by norm_num : (0:ℝ) ≤ 10)
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num]
    exact h.symm
  have hgoal : ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = ((Real.log 10 : ℝ) : ℂ) * ((((Real.exp (-((((1/10) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (10:ℂ) ≠ 0), hL10]
    rw [show ((Real.log 10 : ℝ) : ℂ) * (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = ((-((((1/10) : ℝ)) * Real.log 10) : ℝ) : ℂ) + ((-((3/2) * Real.log 10) : ℝ) : ℂ) * Complex.I from by
      push_cast
      ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have ha : ‖(((Real.log 10 : ℝ) : ℂ)) - (((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((1/10000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hL
  have hM : ‖(((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((460517/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hb : ‖((((Real.exp (-((((1/10) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((99291/125000) : ℝ) : ℂ)‖ ≤ ((7541577769549824004091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1/10) : ℝ)) (Real.log 10) (((2302585/1000000 : ℝ))) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((99291/125000) : ℝ)| ≤ ((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((1/10) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((99291/125000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))) ((99291/125000) : ℝ) hy hyb hSA
      have hR : |(-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1/10) : ℝ)) * Real.log 10)) - ((99291/125000) : ℝ)|
        ≤ |Real.exp (-((((1/10) : ℝ)) * Real.log 10)) - Real.exp (-((((1/10) : ℝ)) * (((2302585/1000000 : ℝ)))))|
          + |Real.exp (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((99291/125000) : ℝ)| := by
      have hsub : Real.exp (-((((1/10) : ℝ)) * Real.log 10)) - ((99291/125000) : ℝ)
          = (Real.exp (-((((1/10) : ℝ)) * Real.log 10)) - Real.exp (-((((1/10) : ℝ)) * (((2302585/1000000 : ℝ))))))
            + (Real.exp (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((99291/125000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1/10) : ℝ)) * Real.log 10)) - Real.exp (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((1/10) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((99291/125000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    obtain ⟨hcS, hsS⟩ := cs_10
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((99291/125000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (((Real.log 10 : ℝ) : ℂ))) (a0 := (((2302585/1000000 : ℝ)) : ℂ))
    (b := ((((Real.exp (-((((1/10) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((99291/125000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((1/10000) : ℝ)) (β := ((7541577769549824004091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/685597979049984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((460517/200000) : ℝ))
    ha hM hb hp hp1 hbd
  have hT : (((2302585/1000000 : ℝ)) : ℂ) * (((99291/125000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((99291/125000) : ℝ) : ℂ)‖ = ((99291/125000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem bb_3 :
    ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((8970740297446611156083730137250609776358299974549227325634000751682715717843702739643353943892766494812312237945515553/12326844761322291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hL10 : Complex.log (10 : ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 10) (by norm_num : (0:ℝ) ≤ 10)
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num]
    exact h.symm
  have hgoal : ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = ((Real.log 10 : ℝ) : ℂ) * ((((Real.exp (-((((3/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (10:ℂ) ≠ 0), hL10]
    rw [show ((Real.log 10 : ℝ) : ℂ) * (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = ((-((((3/20) : ℝ)) * Real.log 10) : ℝ) : ℂ) + ((-((3/2) * Real.log 10) : ℝ) : ℂ) * Complex.I from by
      push_cast
      ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have ha : ‖(((Real.log 10 : ℝ) : ℂ)) - (((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((1/10000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hL
  have hM : ‖(((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((460517/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hb : ‖((((Real.exp (-((((3/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((353973/500000) : ℝ) : ℂ)‖ ≤ ((986147580905783537625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/61634223806611456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((3/20) : ℝ)) (Real.log 10) (((2302585/1000000 : ℝ))) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((353973/500000) : ℝ)| ≤ ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/61634223806611456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((3/20) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((353973/500000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))) ((353973/500000) : ℝ) hy hyb hSA
      have hR : |(-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/61634223806611456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((3/20) : ℝ)) * Real.log 10)) - ((353973/500000) : ℝ)|
        ≤ |Real.exp (-((((3/20) : ℝ)) * Real.log 10)) - Real.exp (-((((3/20) : ℝ)) * (((2302585/1000000 : ℝ)))))|
          + |Real.exp (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((353973/500000) : ℝ)| := by
      have hsub : Real.exp (-((((3/20) : ℝ)) * Real.log 10)) - ((353973/500000) : ℝ)
          = (Real.exp (-((((3/20) : ℝ)) * Real.log 10)) - Real.exp (-((((3/20) : ℝ)) * (((2302585/1000000 : ℝ))))))
            + (Real.exp (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((353973/500000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((3/20) : ℝ)) * Real.log 10)) - Real.exp (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((3/20) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((353973/500000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    obtain ⟨hcS, hsS⟩ := cs_10
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((353973/500000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (((Real.log 10 : ℝ) : ℂ))) (a0 := (((2302585/1000000 : ℝ)) : ℂ))
    (b := ((((Real.exp (-((((3/20) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((353973/500000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((1/10000) : ℝ)) (β := ((986147580905783537625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/61634223806611456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((460517/200000) : ℝ))
    ha hM hb hp hp1 hbd
  have hT : (((2302585/1000000 : ℝ)) : ℂ) * (((353973/500000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((353973/500000) : ℝ) : ℂ)‖ = ((353973/500000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num

private theorem bb_4 :
    ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2914037839934841895309282637656852343649256101766402214691183540857185015824765097170766298603186047854033278412163769/4387827065919897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
  have hL10 : Complex.log (10 : ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 10) (by norm_num : (0:ℝ) ≤ 10)
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num]
    exact h.symm
  have hgoal : ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = ((Real.log 10 : ℝ) : ℂ) * ((((Real.exp (-((((1/5) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) * Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (10:ℂ) ≠ 0), hL10]
    rw [show ((Real.log 10 : ℝ) : ℂ) * (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) = ((-((((1/5) : ℝ)) * Real.log 10) : ℝ) : ℂ) + ((-((3/2) * Real.log 10) : ℝ) : ℂ) * Complex.I from by
      push_cast
      ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hgoal]
  have hL : |Real.log 10 - ((2302585/1000000 : ℝ))| ≤ ((1/10000) : ℝ) := log_10_bnd
  have ha : ‖(((Real.log 10 : ℝ) : ℂ)) - (((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((1/10000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hL
  have hM : ‖(((2302585/1000000 : ℝ)) : ℂ)‖ ≤ ((460517/200000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hb : ‖((((Real.exp (-((((1/5) : ℝ)) * Real.log 10)) : ℝ)) : ℂ)) - (((630957/1000000) : ℝ) : ℂ)‖ ≤ ((219689293824004091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/10461394944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hLip := exp_neg_lip (((1/5) : ℝ)) (Real.log 10) (((2302585/1000000 : ℝ))) (((1/10000) : ℝ))
      (by norm_num) (by positivity) (by norm_num) hL
    have hTal : |Real.exp (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((630957/1000000) : ℝ)| ≤ ((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/10461394944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ) := by
      have hy : -((((1/5) : ℝ)) * ((2302585/1000000 : ℝ))) ≤ 0 := by norm_num
      have hyb : |(-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ))))| ≤ 8 := by norm_num
      have hSA : |(∑ m ∈ Finset.range 16, (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))) ^ m / ((m.factorial : ℝ)))
          - ((630957/1000000) : ℝ)| ≤ (1/1000000:ℝ) := by
        norm_num [Finset.sum_range_succ]
      have h16 := exp_taylor16 (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))) ((630957/1000000) : ℝ) hy hyb hSA
      have hR : |(-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ))))| ^ 16 / ((16:ℕ).factorial : ℝ) * 2 = ((4091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/10461394944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
        norm_num
      rw [hR] at h16
      linarith [h16]
    have e : |Real.exp (-((((1/5) : ℝ)) * Real.log 10)) - ((630957/1000000) : ℝ)|
        ≤ |Real.exp (-((((1/5) : ℝ)) * Real.log 10)) - Real.exp (-((((1/5) : ℝ)) * (((2302585/1000000 : ℝ)))))|
          + |Real.exp (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((630957/1000000) : ℝ)| := by
      have hsub : Real.exp (-((((1/5) : ℝ)) * Real.log 10)) - ((630957/1000000) : ℝ)
          = (Real.exp (-((((1/5) : ℝ)) * Real.log 10)) - Real.exp (-((((1/5) : ℝ)) * (((2302585/1000000 : ℝ))))))
            + (Real.exp (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((630957/1000000) : ℝ)) := by ring
      rw [hsub]
      have hh := norm_add_le (Real.exp (-((((1/5) : ℝ)) * Real.log 10)) - Real.exp (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))))
        (Real.exp (-((((1/5) : ℝ)) * ((2302585/1000000 : ℝ)))) - ((630957/1000000) : ℝ))
      simpa [Real.norm_eq_abs] using hh
    linarith [hLip, hTal, e]
  have hp : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I) - ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    obtain ⟨hcS, hsS⟩ := cs_10
    have hpc := phase_le ((3/2) * Real.log 10) ((3/2) * ((2302585/1000000 : ℝ))) ((-951653/1000000) : ℝ) ((153619/500000) : ℝ)
      (((241625750722212222841389553430972377539989137598562205144664298763634881088929687987221741310569/6163422380661145600000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (1/1000000:ℝ)) ((3/2) * ((1/10000) : ℝ)) (by positivity) (by positivity)
      (by
        rw [show (3/2) * Real.log 10 - (3/2) * ((2302585/1000000 : ℝ)) = (3/2) * (Real.log 10 - ((2302585/1000000 : ℝ))) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        exact mul_le_mul_of_nonneg_left hL (by norm_num))
      hcS hsS
    rw [show -(((3/2) * Real.log 10 : ℝ) : ℂ) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at hpc
    refine hpc.trans ?_
    norm_num
  have hp1 : ‖Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)‖ ≤ 1 := by
    have h := norm_exp_pure_I ((3/2) * Real.log 10)
    rw [show ((↑(-((3/2) * Real.log 10)) : ℂ)) = -((3/2) * ((Real.log 10 : ℝ) : ℂ)) from by
      push_cast
      ring] at h
    exact le_of_eq h
  have hbd : ‖(((630957/1000000) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hkey := norm_mul3_sub
    (a := (((Real.log 10 : ℝ) : ℂ))) (a0 := (((2302585/1000000 : ℝ)) : ℂ))
    (b := ((((Real.exp (-((((1/5) : ℝ)) * Real.log 10)) : ℝ)) : ℂ))) (b0 := (((630957/1000000) : ℝ) : ℂ))
    (p := Complex.exp ((-((3/2) * ((Real.log 10 : ℝ) : ℂ))) * Complex.I)) (p0 := ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I))
    (α := ((1/10000) : ℝ)) (β := ((219689293824004091953305258551759409804627190509196429899534260736086041496024719044879488724415099692481/10461394944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (pq := ((1172302530202045208441389553430972377539989137598562205144664298763634881088929687987221741310569/3081711190330572800000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) (M := ((460517/200000) : ℝ))
    ha hM hb hp hp1 hbd
  have hT : (((2302585/1000000 : ℝ)) : ℂ) * (((630957/1000000) : ℝ) : ℂ)
      * ((((-951653/1000000) : ℝ) : ℂ) + (((153619/500000) : ℝ) : ℂ) * Complex.I) = ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hbnorm : ‖(((630957/1000000) : ℝ) : ℂ)‖ = ((630957/1000000) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hT, hbnorm] at hkey
  refine hkey.trans ?_
  norm_num


set_option maxHeartbeats 2000000 in
private theorem aux_0 :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (((((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) - 1) * Complex.log n) / (n : ℂ) ^ ((((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) -
        (10 : ℂ) ^ (1 - ((((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) * Complex.log 10‖ ≤ 9 / 10 := by
  have hA : ((((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - 1) = ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hB : (((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) = ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  rw [hA, hB]
  have e10 : Finset.Icc (1 : ℕ) 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [e10]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have s1 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := tb_0_1
  have s2 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((11/1000000) : ℝ) := tb_0_2
  have s3 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1/15625) : ℝ) := tb_0_3
  have s4 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((587/1000000) : ℝ) := tb_0_4
  have s5 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((63/1000000) : ℝ) := tb_0_5
  have s6 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((147/250000) : ℝ) := tb_0_6
  have s7 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((67/1000000) : ℝ) := tb_0_7
  have s8 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((601/1000000) : ℝ) := tb_0_8
  have s9 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((123/200000) : ℝ) := tb_0_9
  have s10 : ‖(1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((637/1000000) : ℝ) := tb_0_10
  have sB : ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((602918710134127980261396992977371106387583177679477071026605368873732844534430633122811394643119304173/616342238066114560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := bb_0
  have key : ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + (1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I))))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))))))) + (((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
  rw [key]
  have c9 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))‖ ≤ (((123/200000) : ℝ) + ((637/1000000) : ℝ)) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))
    linarith [h, s9, s10]
  have c8 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))‖ ≤ (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))
    linarith [h, s8, c9]
  have c7 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))‖ ≤ (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ)))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))
    linarith [h, s7, c8]
  have c6 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))‖ ≤ (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ))))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))
    linarith [h, s6, c7]
  have c5 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))‖ ≤ (((63/1000000) : ℝ) + (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ)))))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))
    linarith [h, s5, c6]
  have c4 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))))‖ ≤ (((587/1000000) : ℝ) + (((63/1000000) : ℝ) + (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ))))))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))
    linarith [h, s4, c5]
  have c3 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))‖ ≤ (((1/15625) : ℝ) + (((587/1000000) : ℝ) + (((63/1000000) : ℝ) + (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ)))))))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))))
    linarith [h, s3, c4]
  have c2 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))))))‖ ≤ (((11/1000000) : ℝ) + (((1/15625) : ℝ) + (((587/1000000) : ℝ) + (((63/1000000) : ℝ) + (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ))))))))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))
    linarith [h, s2, c3]
  have c1 : ‖(((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))))‖ ≤ ((0:ℝ) + (((11/1000000) : ℝ) + (((1/15625) : ℝ) + (((587/1000000) : ℝ) + (((63/1000000) : ℝ) + (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ)))))))))) := by
    have h := norm_add_le ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))))))
    linarith [h, s1, c2]
  have res0 : ‖((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((7403799/10000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I) = ((((1245397100508353579/2000000000000000000) : ℝ) : ℂ) + (((160204312211809333/400000000000000000) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ext_iff]
      constructor <;> simp <;> norm_num
    rw [h]
    exact norm_rat_le ((1245397100508353579/2000000000000000000) : ℝ) ((160204312211809333/400000000000000000) : ℝ) ((7403799/10000000) : ℝ) (by norm_num) (by norm_num)
  have res : ‖((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((7403799/10000000) : ℝ) + ((602918710134127980261396992977371106387583177679477071026605368873732844534430633122811394643119304173/616342238066114560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I)) + (((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
    rw [h]
    have h2 := norm_add_le (((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I)) (((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
    have h3 : ‖((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((602918710134127980261396992977371106387583177679477071026605368873732844534430633122811394643119304173/616342238066114560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      rw [show ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = -(((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-438252384601/200000000000) : ℝ) : ℂ) + (((70744161023/100000000000) : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
      exact sB
    linarith [h2, res0, h3]
  have hfin : ((0:ℝ) + (((11/1000000) : ℝ) + (((1/15625) : ℝ) + (((587/1000000) : ℝ) + (((63/1000000) : ℝ) + (((147/250000) : ℝ) + (((67/1000000) : ℝ) + (((601/1000000) : ℝ) + (((123/200000) : ℝ) + ((637/1000000) : ℝ)))))))))) + (((7403799/10000000) : ℝ) + ((602918710134127980261396992977371106387583177679477071026605368873732844534430633122811394643119304173/616342238066114560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) ≤ 9 / 10 := by norm_num
  have hsplit := norm_add_le (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I))))))))))) (((1:ℂ) + (((((-780103034983/4000000000000) : ℝ) : ℂ) + (((-2777681768301/4000000000000) : ℝ) : ℂ) * Complex.I) + (((((-71669319484942179/125000000000000000) : ℝ) : ℂ) + (((-29002109587528077/100000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-460637633321/800000000000) : ℝ) : ℂ) + (((69635145177/2000000000000) : ℝ) : ℂ) * Complex.I) + (((((-2352192596249/5000000000000) : ℝ) : ℂ) + (((569066704237/2500000000000) : ℝ) : ℂ) * Complex.I) + (((((-692438484186031957/2000000000000000000) : ℝ) : ℂ) + (((4118573805297803/12500000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4628704199434029/20000000000000000) : ℝ) : ℂ) + (((750250402463133/2000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1069705468601/8000000000000) : ℝ) : ℂ) + (((386995305947/1000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1070616062382867/20000000000000000) : ℝ) : ℂ) + (((30314413949889069/80000000000000000) : ℝ) : ℂ) * Complex.I) + ((((21901883069/2000000000000) : ℝ) : ℂ) + (((1437652353803/4000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((0) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
  linarith [hsplit, c1, res, hfin]

set_option maxHeartbeats 2000000 in
private theorem aux_1 :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (((((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) - 1) * Complex.log n) / (n : ℂ) ^ ((((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) -
        (10 : ℂ) ^ (1 - ((((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) * Complex.log 10‖ ≤ 9 / 10 := by
  have hA : ((((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - 1) = ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hB : (((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) = ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  rw [hA, hB]
  have e10 : Finset.Icc (1 : ℕ) 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [e10]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have s1 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := tb_1_1
  have s2 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2885860774165020538279198247009830692968264261663689683141488889493802705696837488182534190391546955690061278348867015033036749/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_2
  have s3 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((25840003629872974999988090204664311715516679919044418430996360499278229747031604147059580433239275974892397074733751363/421093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_3
  have s4 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_4
  have s5 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_5
  have s6 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_6
  have s7 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_7
  have s8 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_8
  have s9 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_9
  have s10 : ‖(1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_1_10
  have sB : ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((7940303788202043975771293966899344493048853287893562997886125834569975907200806949107974123460321125906366324107076122297/8986269831003950284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := bb_1
  have key : ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + (1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I))))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) + (((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
  rw [key]
  have c9 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))‖ ≤ (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))
    linarith [h, s9, s10]
  have c8 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))‖ ≤ (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))
    linarith [h, s8, c9]
  have c7 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))‖ ≤ (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))
    linarith [h, s7, c8]
  have c6 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))‖ ≤ (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))
    linarith [h, s6, c7]
  have c5 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))‖ ≤ (((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))
    linarith [h, s5, c6]
  have c4 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))))‖ ≤ (((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))
    linarith [h, s4, c5]
  have c3 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))‖ ≤ (((25840003629872974999988090204664311715516679919044418430996360499278229747031604147059580433239275974892397074733751363/421093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))))
    linarith [h, s3, c4]
  have c2 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))))))‖ ≤ (((2885860774165020538279198247009830692968264261663689683141488889493802705696837488182534190391546955690061278348867015033036749/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((25840003629872974999988090204664311715516679919044418430996360499278229747031604147059580433239275974892397074733751363/421093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))
    linarith [h, s2, c3]
  have c1 : ‖(((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))))‖ ≤ ((0:ℝ) + (((2885860774165020538279198247009830692968264261663689683141488889493802705696837488182534190391546955690061278348867015033036749/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((25840003629872974999988090204664311715516679919044418430996360499278229747031604147059580433239275974892397074733751363/421093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) := by
    have h := norm_add_le ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))))))
    linarith [h, s1, c2]
  have res0 : ‖((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3687717/5000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I) = ((((6340037615297747071/10000000000000000000) : ℝ) : ℂ) + (((1507365390998714431/4000000000000000000) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ext_iff]
      constructor <;> simp <;> norm_num
    rw [h]
    exact norm_rat_le ((6340037615297747071/10000000000000000000) : ℝ) ((1507365390998714431/4000000000000000000) : ℝ) ((3687717/5000000) : ℝ) (by norm_num) (by norm_num)
  have res : ‖((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((3687717/5000000) : ℝ) + ((7940303788202043975771293966899344493048853287893562997886125834569975907200806949107974123460321125906366324107076122297/8986269831003950284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
    rw [h]
    have h2 := norm_add_le (((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I)) (((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
    have h3 : ‖((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((7940303788202043975771293966899344493048853287893562997886125834569975907200806949107974123460321125906366324107076122297/8986269831003950284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      rw [show ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = -(((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-390592876028025851/200000000000000000) : ℝ) : ℂ) + (((63050804255909773/100000000000000000) : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
      exact sB
    linarith [h2, res0, h3]
  have hfin : ((0:ℝ) + (((2885860774165020538279198247009830692968264261663689683141488889493802705696837488182534190391546955690061278348867015033036749/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((25840003629872974999988090204664311715516679919044418430996360499278229747031604147059580433239275974892397074733751363/421093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1285913728177093889848719683450533322866770978821631771055679056994442955650281313590950721572363817442032021623093528161671/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6768786134909986797520254803593132733947108131985075124868740421035495978724461306895029216500436600141365179385699626958873/110387200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((8300466676221036090438184563282946269913556255259218001336631783044423091493146010684184351004862601211479922388278281070453033023/14468671078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17375617204462007241959329507017925232021481817002267718878086949196612815920806029048491736980286534173371340651/268703891456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((120630945684158778749091536047715754203772135190565918198381626339435309749963249053696299113645866108422147444005931430154823/205004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((194597015342790881947024186775986925411250661342772193909917325566178702410517262989663852870661192857218813/323140839311207070433280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((153528772189278200427320199947387255280850119955908092483080270816450906875035169077550831361582351315085923605957923137/246536895226445824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) + (((3687717/5000000) : ℝ) + ((7940303788202043975771293966899344493048853287893562997886125834569975907200806949107974123460321125906366324107076122297/8986269831003950284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) ≤ 9 / 10 := by norm_num
  have hsplit := norm_add_le (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) (((1:ℂ) + (((((-492149358878953487/2500000000000000000) : ℝ) : ℂ) + (((-1640832022212010479/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-541374562577732159/1000000000000000000) : ℝ) : ℂ) + (((-643100010132422411/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-661704056170878307/1250000000000000000) : ℝ) : ℂ) + (((9321460670238327/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-132179076006500061/312500000000000000) : ℝ) : ℂ) + (((274876466507256141/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-121712753092687971/400000000000000000) : ℝ) : ℂ) + (((1228953237073202289/4000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1976800172407731/10000000000000000) : ℝ) : ℂ) + (((68626730087527887/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-33999551005367769/312500000000000000) : ℝ) : ℂ) + (((218150896724632707/625000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-29723518976705937/800000000000000000) : ℝ) : ℂ) + (((135130381527222843/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((624794802784453/32000000000000000) : ℝ) : ℂ) + (((634348756812287/2000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
  linarith [hsplit, c1, res, hfin]

set_option maxHeartbeats 2000000 in
private theorem aux_2 :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (((((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) - 1) * Complex.log n) / (n : ℂ) ^ ((((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) -
        (10 : ℂ) ^ (1 - ((((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) * Complex.log 10‖ ≤ 9 / 10 := by
  have hA : ((((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - 1) = ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hB : (((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) = ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  rw [hA, hB]
  have e10 : Finset.Icc (1 : ℕ) 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [e10]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have s1 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := tb_2_1
  have s2 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1248732642435417942748572869227845055902326473462505451354210215405861031620735540517796108297041093363614941655850602791/131072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_2
  have s3 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((79908578573929092136048890813429868932568745601231098467214615880854880335496729708131886575192067884646355378586103/1336479187011718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_3
  have s4 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_4
  have s5 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_5
  have s6 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_6
  have s7 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_7
  have s8 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_8
  have s9 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_9
  have s10 : ‖(1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_2_10
  have sB : ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((439072581393920145573624783895741413499425098712214334707759644939638545041470994068811924723738128957123348060348563/548478383239987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := bb_2
  have key : ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + (1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I))))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) + (((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
  rw [key]
  have c9 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))‖ ≤ (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))
    linarith [h, s9, s10]
  have c8 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))‖ ≤ (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))
    linarith [h, s8, c9]
  have c7 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))‖ ≤ (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))
    linarith [h, s7, c8]
  have c6 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))‖ ≤ (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))
    linarith [h, s6, c7]
  have c5 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))‖ ≤ (((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))
    linarith [h, s5, c6]
  have c4 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))))‖ ≤ (((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))
    linarith [h, s4, c5]
  have c3 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))‖ ≤ (((79908578573929092136048890813429868932568745601231098467214615880854880335496729708131886575192067884646355378586103/1336479187011718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))))
    linarith [h, s3, c4]
  have c2 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))))))‖ ≤ (((1248732642435417942748572869227845055902326473462505451354210215405861031620735540517796108297041093363614941655850602791/131072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((79908578573929092136048890813429868932568745601231098467214615880854880335496729708131886575192067884646355378586103/1336479187011718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))
    linarith [h, s2, c3]
  have c1 : ‖(((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))))‖ ≤ ((0:ℝ) + (((1248732642435417942748572869227845055902326473462505451354210215405861031620735540517796108297041093363614941655850602791/131072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((79908578573929092136048890813429868932568745601231098467214615880854880335496729708131886575192067884646355378586103/1336479187011718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) := by
    have h := norm_add_le ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))))))
    linarith [h, s1, c2]
  have res0 : ‖((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((7359167/10000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I) = ((((6442736894831043551/10000000000000000000) : ℝ) : ℂ) + (((3556469935240663361/10000000000000000000) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ext_iff]
      constructor <;> simp <;> norm_num
    rw [h]
    exact norm_rat_le ((6442736894831043551/10000000000000000000) : ℝ) ((3556469935240663361/10000000000000000000) : ℝ) ((7359167/10000000) : ℝ) (by norm_num) (by norm_num)
  have res : ‖((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((7359167/10000000) : ℝ) + ((439072581393920145573624783895741413499425098712214334707759644939638545041470994068811924723738128957123348060348563/548478383239987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I)) + (((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
    rw [h]
    have h2 := norm_add_le (((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I)) (((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
    have h3 : ‖((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((439072581393920145573624783895741413499425098712214334707759644939638545041470994068811924723738128957123348060348563/548478383239987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      rw [show ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = -(((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-43514517519417891/25000000000000000) : ℝ) : ℂ) + (((7024258492134693/12500000000000000) : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
      exact sB
    linarith [h2, res0, h3]
  have hfin : ((0:ℝ) + (((1248732642435417942748572869227845055902326473462505451354210215405861031620735540517796108297041093363614941655850602791/131072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((79908578573929092136048890813429868932568745601231098467214615880854880335496729708131886575192067884646355378586103/1336479187011718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((76553452831436655887773687834551138409103428124121721201369223955381487734979727612821579881686755968601913739386999283/137500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1909235422477928422507166203888226261497346774945778826305252273602766829219170516027685933479076407265460706946458717948739/31925643750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((12891850191213958057815350787009573901377032067954037725473758871872974455046292194633914602806273004778250451808792751544758679/22960537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((2640406105777487383996116214415996615884436633852917047026466901769701972902352901830005200739775977088385303539/41845579776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((73768212696731174894826815725716146331000356102503755386978997559667261551339224685611061012508142956792023213493708119802749/127702575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((17007124238016828887028638693850664414526362138794108376506658588142578025726234792976517352196051314305079/28756063459212640911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((13407595411200808982385794232076710220796935811280898537512121596296411335524648547052718737561074634272301290125790243/21939135329599488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) + (((7359167/10000000) : ℝ) + ((439072581393920145573624783895741413499425098712214334707759644939638545041470994068811924723738128957123348060348563/548478383239987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) ≤ 9 / 10 := by norm_num
  have hsplit := norm_add_le (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) (((1:ℂ) + (((((-991714163854656797/5000000000000000000) : ℝ) : ℂ) + (((-1550088318524333337/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-10223496254816043/20000000000000000) : ℝ) : ℂ) + (((-567836015908318473/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-1216420394701936833/2500000000000000000) : ℝ) : ℂ) + (((28331015927084559/500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-475044861416818329/1250000000000000000) : ℝ) : ℂ) + (((265012376042740851/1250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-21359189489766569/80000000000000000) : ℝ) : ℂ) + (((2863844507441567339/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-840966325409649/5000000000000000) : ℝ) : ℂ) + (((7846188100816551/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-437503596662027703/5000000000000000000) : ℝ) : ℂ) + (((1574048298197703657/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-9442391181334371/400000000000000000) : ℝ) : ℂ) + (((120468264782654763/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((52209024444210003/2000000000000000000) : ℝ) : ℂ) + (((559746355213088577/2000000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/10) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
  linarith [hsplit, c1, res, hfin]

set_option maxHeartbeats 2000000 in
private theorem aux_3 :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (((((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) - 1) * Complex.log n) / (n : ℂ) ^ ((((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) -
        (10 : ℂ) ^ (1 - ((((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) * Complex.log 10‖ ≤ 9 / 10 := by
  have hA : ((((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - 1) = ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hB : (((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) = ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  rw [hA, hB]
  have e10 : Finset.Icc (1 : ℕ) 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [e10]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have s1 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := tb_3_1
  have s2 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2742967375061064416619498384264777507049530733481163477694796723799776742822426604587926788155673007309369181892753333954926191/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_2
  have s3 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((3257047610340980943353255694499195526056827975336031434861071316413975800710906763112731639194918627455600211556377969/55859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_3
  have s4 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_4
  have s5 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_5
  have s6 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_6
  have s7 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_7
  have s8 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_8
  have s9 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_9
  have s10 : ‖(1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_3_10
  have sB : ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((8970740297446611156083730137250609776358299974549227325634000751682715717843702739643353943892766494812312237945515553/12326844761322291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := bb_3
  have key : ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + (1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I))))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) + (((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
  rw [key]
  have c9 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))‖ ≤ (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))
    linarith [h, s9, s10]
  have c8 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))‖ ≤ (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))
    linarith [h, s8, c9]
  have c7 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))‖ ≤ (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))
    linarith [h, s7, c8]
  have c6 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))‖ ≤ (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))
    linarith [h, s6, c7]
  have c5 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))‖ ≤ (((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))
    linarith [h, s5, c6]
  have c4 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))))‖ ≤ (((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))
    linarith [h, s4, c5]
  have c3 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))‖ ≤ (((3257047610340980943353255694499195526056827975336031434861071316413975800710906763112731639194918627455600211556377969/55859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))))
    linarith [h, s3, c4]
  have c2 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))))))‖ ≤ (((2742967375061064416619498384264777507049530733481163477694796723799776742822426604587926788155673007309369181892753333954926191/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((3257047610340980943353255694499195526056827975336031434861071316413975800710906763112731639194918627455600211556377969/55859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))
    linarith [h, s2, c3]
  have c1 : ‖(((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))))‖ ≤ ((0:ℝ) + (((2742967375061064416619498384264777507049530733481163477694796723799776742822426604587926788155673007309369181892753333954926191/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((3257047610340980943353255694499195526056827975336031434861071316413975800710906763112731639194918627455600211556377969/55859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) := by
    have h := norm_add_le ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))))))
    linarith [h, s1, c2]
  have res0 : ‖((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((7352679/10000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I) = ((((13073514434272478163/20000000000000000000) : ℝ) : ℂ) + (((26300042522842321/78125000000000000) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ext_iff]
      constructor <;> simp <;> norm_num
    rw [h]
    exact norm_rat_le ((13073514434272478163/20000000000000000000) : ℝ) ((26300042522842321/78125000000000000) : ℝ) ((7352679/10000000) : ℝ) (by norm_num) (by norm_num)
  have res : ‖((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((7352679/10000000) : ℝ) + ((8970740297446611156083730137250609776358299974549227325634000751682715717843702739643353943892766494812312237945515553/12326844761322291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I)) + (((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
    rw [h]
    have h2 := norm_add_le (((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I)) (((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
    have h3 : ‖((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((8970740297446611156083730137250609776358299974549227325634000751682715717843702739643353943892766494812312237945515553/12326844761322291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      rw [show ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = -(((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-155129511334369773/100000000000000000) : ℝ) : ℂ) + (((25041522909794379/50000000000000000) : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
      exact sB
    linarith [h2, res0, h3]
  have hfin : ((0:ℝ) + (((2742967375061064416619498384264777507049530733481163477694796723799776742822426604587926788155673007309369181892753333954926191/295279001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((3257047610340980943353255694499195526056827975336031434861071316413975800710906763112731639194918627455600211556377969/55859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((1224943768712253590923559572254219769816996984776479726573305998497872108411051978490147163936997466660712165696653861127593/2252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((6789811024639135131977289276785073603933850646408432910838626994622336815743140370574854501048126138032911014258888314077008167/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((103534457602392250472910567395254239011863825207838280544210342735795512724771021282403737972117069589222128877655058335837702042917/188092724019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((854922996081843505769084852098910067303165052863945385659078006406914270718413411122986469046758282387838424408109/13850464223232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((66045201223933872726952565034468337568520393966848366955133268151229365025385859692307615043270776779953621124774496247033738303/116237721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((15238882659226038937457378849922767034412599996659475436378193509782085136530978242231193134780002051501519291/26174407984207772705095680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((12013201929138048145716074554489613386774816329689502357291590015240004682408645186077312103340590751691548487813733585111/19969488513342111744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) + (((7352679/10000000) : ℝ) + ((8970740297446611156083730137250609776358299974549227325634000751682715717843702739643353943892766494812312237945515553/12326844761322291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) ≤ 9 / 10 := by norm_num
  have hsplit := norm_add_le (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) (((1:ℂ) + (((((-6383868191172451/32000000000000000) : ℝ) : ℂ) + (((-18734314499227467/32000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-48265614359178237/100000000000000000) : ℝ) : ℂ) + (((-49877973349345431/250000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-279455381516747303/625000000000000000) : ℝ) : ℂ) + (((130321653150970827/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-106627944438830489/312500000000000000) : ℝ) : ℂ) + (((2040240839317414867/10000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-467705918384942549/2000000000000000000) : ℝ) : ℂ) + (((5336930854847871877/20000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-178093447488219/1250000000000000) : ℝ) : ℂ) + (((57408384524589021/200000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-69348576264290317/1000000000000000000) : ℝ) : ℂ) + (((567872305959750661/2000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-4989952008911457/400000000000000000) : ℝ) : ℂ) + (((53698037299887573/200000000000000000) : ℝ) : ℂ) * Complex.I) + ((((62043678073032651/2000000000000000000) : ℝ) : ℂ) + (((123465254317315281/500000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((3/20) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
  linarith [hsplit, c1, res, hfin]

set_option maxHeartbeats 2000000 in
private theorem aux_4 :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (((((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) - 1) * Complex.log n) / (n : ℂ) ^ ((((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) -
        (10 : ℂ) ^ (1 - ((((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))) * Complex.log 10‖ ≤ 9 / 10 := by
  have hA : ((((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - 1) = ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hB : (((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) = ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> norm_num
  rw [hA, hB]
  have e10 : Finset.Icc (1 : ℕ) 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [e10]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have s1 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)‖ ≤ (0:ℝ) := tb_4_1
  have s2 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((653121619104233203069232964930790672926854482063872069865467249236160637670854578428305305124241269729045862408841276190297/72089600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_2
  have s3 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((152111848446609761239566881207490725195532509762430959599129585364321987208147697785128548689702602746542240654083797/2672958374023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_3
  have s4 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_4
  have s5 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_5
  have s6 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_6
  have s7 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_7
  have s8 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_8
  have s9 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_9
  have s10 : ‖(1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := tb_4_10
  have sB : ‖((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2914037839934841895309282637656852343649256101766402214691183540857185015824765097170766298603186047854033278412163769/4387827065919897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := bb_4
  have key : ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) + (1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I))))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) + (((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
  rw [key]
  have c9 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))‖ ≤ (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))
    linarith [h, s9, s10]
  have c8 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))‖ ≤ (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))
    linarith [h, s8, c9]
  have c7 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))‖ ≤ (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))
    linarith [h, s7, c8]
  have c6 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))‖ ≤ (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))
    linarith [h, s6, c7]
  have c5 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))‖ ≤ (((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))
    linarith [h, s5, c6]
  have c4 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))))‖ ≤ (((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))
    linarith [h, s4, c5]
  have c3 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))‖ ≤ (((152111848446609761239566881207490725195532509762430959599129585364321987208147697785128548689702602746542240654083797/2672958374023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))))
    linarith [h, s3, c4]
  have c2 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))))))‖ ≤ (((653121619104233203069232964930790672926854482063872069865467249236160637670854578428305305124241269729045862408841276190297/72089600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((152111848446609761239566881207490725195532509762430959599129585364321987208147697785128548689702602746542240654083797/2672958374023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ))))))))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))
    linarith [h, s2, c3]
  have c1 : ‖(((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))))‖ ≤ ((0:ℝ) + (((653121619104233203069232964930790672926854482063872069865467249236160637670854578428305305124241269729045862408841276190297/72089600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((152111848446609761239566881207490725195532509762430959599129585364321987208147697785128548689702602746542240654083797/2672958374023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) := by
    have h := norm_add_le ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))))))
    linarith [h, s1, c2]
  have res0 : ‖((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I)‖ ≤ ((7353927/10000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I) = ((((1655823941014121151/2500000000000000000) : ℝ) : ℂ) + (((639130188391068643/2000000000000000000) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ext_iff]
      constructor <;> simp <;> norm_num
    rw [h]
    exact norm_rat_le ((1655823941014121151/2500000000000000000) : ℝ) ((639130188391068643/2000000000000000000) : ℝ) ((7353927/10000000) : ℝ) (by norm_num) (by norm_num)
  have res : ‖((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((7353927/10000000) : ℝ) + ((2914037839934841895309282637656852343649256101766402214691183540857185015824765097170766298603186047854033278412163769/4387827065919897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    have h : ((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = (((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I)) + (((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))) := by ring
    rw [h]
    have h2 := norm_add_le (((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I)) (((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
    have h3 : ‖((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ))‖ ≤ ((2914037839934841895309282637656852343649256101766402214691183540857185015824765097170766298603186047854033278412163769/4387827065919897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      rw [show ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) = -(((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)) - ((((-276518409830693157/200000000000000000) : ℝ) : ℂ) + (((44636523606589011/100000000000000000) : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
      exact sB
    linarith [h2, res0, h3]
  have hfin : ((0:ℝ) + (((653121619104233203069232964930790672926854482063872069865467249236160637670854578428305305124241269729045862408841276190297/72089600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((152111848446609761239566881207490725195532509762430959599129585364321987208147697785128548689702602746542240654083797/2672958374023437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((292403902573884621639043072588984879068885721844376294625768833741521337190389671660914402327763750880158442158798277939/550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((714875476612232356687188155750924982298125687860031689936360023705044020317495086696357752913108849005196992736659793067/12512500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((272693137985904758547807653662029071894973704981038744082848486756541409571297844630112976463790584116908118733350136663809951/504627200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((556035419240291729432244001231182058898046160868702506136480108433510761995906821026855496452815561324408987/9184215040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((196145631727866765518305907852283395976724728537425816871650179234316480306160534838461297664879059122629933828648416339049/350350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + (((362552777497269518933581136417247494040025044990665264681136190232780227963806847065616236281593379503/631134451779701309440000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) + ((35764563530061702931341309794164087052774862193342419805781625405628542231407879943685567779485443418909657924180023/60189671686144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)))))))))) + (((7353927/10000000) : ℝ) + ((2914037839934841895309282637656852343649256101766402214691183540857185015824765097170766298603186047854033278412163769/4387827065919897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)) ≤ 9 / 10 := by norm_num
  have hsplit := norm_add_le (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((1 : ℕ) : ℂ)) / (((1 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - (1:ℂ)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((2 : ℕ) : ℂ)) / (((2 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((3 : ℕ) : ℂ)) / (((3 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((4 : ℕ) : ℂ)) / (((4 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((5 : ℕ) : ℂ)) / (((5 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((6 : ℕ) : ℂ)) / (((6 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((7 : ℕ) : ℂ)) / (((7 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((8 : ℕ) : ℂ)) / (((8 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I)) + (((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((9 : ℕ) : ℂ)) / (((9 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I)) + ((1 - ((((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I) * Complex.log ((10 : ℕ) : ℂ)) / (((10 : ℕ) : ℂ) ^ ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) - ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I))))))))))) (((1:ℂ) + (((((-80136199765037539/400000000000000000) : ℝ) : ℂ) + (((-220998847083384213/400000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-113931767063834269/250000000000000000) : ℝ) : ℂ) + (((-435484580659711717/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-410791342800893577/1000000000000000000) : ℝ) : ℂ) + (((1806688564967403/25000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-382644075268878031/1250000000000000000) : ℝ) : ℂ) + (((30625914593344763/156250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-408872230104445609/2000000000000000000) : ℝ) : ℂ) + (((1242778752070419347/5000000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-240161674099941/2000000000000000) : ℝ) : ℂ) + (((1640700393188481/6250000000000000) : ℝ) : ℂ) * Complex.I) + (((((-269640728548849249/5000000000000000000) : ℝ) : ℂ) + (((640225315256881483/2500000000000000000) : ℝ) : ℂ) * Complex.I) + (((((-680847003904023/200000000000000000) : ℝ) : ℂ) + (((95738184932866113/400000000000000000) : ℝ) : ℂ) * Complex.I) + ((((3456103076759287/100000000000000000) : ℝ) : ℂ) + (((87137792991403337/400000000000000000) : ℝ) : ℂ) * Complex.I)))))))))) - ((10 : ℂ) ^ (1 - ((1 : ℂ) + (((1/5) : ℝ) : ℂ) + ((3/2 : ℝ) : ℂ) * Complex.I)) * Complex.log (10 : ℂ)))
  linarith [hsplit, c1, res, hfin]

/-- LEAF: S3-18-p2 grid point `k = 0` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 1 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.74035`.  MEDIUM. -/
theorem deriv_main_part_grid_le_0 (z : ℂ) (hz : z = ((1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  rw [hz]
  exact aux_0

/-- LEAF: S3-18-p2 grid point `k = 1` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 21 / 20 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73751`.  MEDIUM. -/
theorem deriv_main_part_grid_le_1 (z : ℂ) (hz : z = ((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  rw [hz]
  exact aux_1

/-- LEAF: S3-18-p2 grid point `k = 2` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 11 / 10 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73589`.  MEDIUM. -/
theorem deriv_main_part_grid_le_2 (z : ℂ) (hz : z = ((11 / 10 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  rw [hz]
  exact aux_2

/-- LEAF: S3-18-p2 grid point `k = 3` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 23 / 20 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73524`.  MEDIUM. -/
theorem deriv_main_part_grid_le_3 (z : ℂ) (hz : z = ((23 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  rw [hz]
  exact aux_3

/-- LEAF: S3-18-p2 grid point `k = 4` of `B1129S3_sub.deriv_main_part_grid_le`: the derivative
`M'` at `z = 6 / 5 + 3i/2` has norm at most `9/10`; ten complex powers `n^{-z}` and `10^{1-z}`
evaluated with explicit `exp`, `cos`, `sin`, `log` bounds.  mpmath at 30 digits gives
`0.73538`.  MEDIUM. -/
theorem deriv_main_part_grid_le_4 (z : ℂ) (hz : z = ((6 / 5 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  rw [hz]
  exact aux_4

/-- The parent LEAF `B1129S3_sub.deriv_main_part_grid_le`, verbatim, from the five per grid
point leaves by cases on `k ≤ 4`.  Proved from leaves. -/
theorem deriv_main_part_grid_le_of_leaves (k : ℕ) (hk : k ≤ 4) (z : ℂ)
    (hz : z = ((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  interval_cases k
  · exact deriv_main_part_grid_le_0 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_1 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_2 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_3 z (by rw [hz]; norm_num)
  · exact deriv_main_part_grid_le_4 z (by rw [hz]; norm_num)

/-- LEAF: the derivative `M'` at the five grid points `1 + k/20 + 3i/2`, `k ≤ 4`, the finite
evaluation step of the grid plus Lipschitz bound for `‖M'‖` inside the mean value step of
`norm_main_part_sub_le`; ten complex powers evaluated with explicit `exp`, `cos`, `sin`, `log`
bounds.  mpmath at 30 digits gives `0.74034, 0.73751, 0.73589, 0.73524, 0.73537`, all below
`9/10`.  MEDIUM. -/
theorem deriv_main_part_grid_le (k : ℕ) (hk : k ≤ 4) (z : ℂ)
    (hz : z = ((1 + (k : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by
  exact deriv_main_part_grid_le_of_leaves k hk z hz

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
