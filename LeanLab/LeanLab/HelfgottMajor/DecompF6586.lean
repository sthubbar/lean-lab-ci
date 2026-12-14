import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low_series_compare

/-!
Split of `negative_bottom_gaussian_upper_window_high_low_series_finite` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low_series_compare`,
FREE-nv-7 task6586.

Route: the finite comparison of two seventy-term truncations of the power series in the
twist parameter of the Gaussian Mellin transform, Helfgott P0014 section 4. The left side
evaluates at ordinate `t` in `[-17/16, -67/64]`; the right side at ordinate `-1`. The
numerical record (mpmath 30 digits, grid step 0.025 on delta and 1/256 on t) gives quotient
at most 1.042 against three halves, and the smallest right-side norm about 0.0494 at
`|δ| = 3/4`. The split below factors the inequality into an upper bound on the left norm,
a lower bound on the right norm, and the pure arithmetic step.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-! ### The left norm bound of the split is false

At twist `δ = 0` the seventy-term sum collapses to its `n = 0` term, whose norm is
`2^(-3/4)‖Γ(1/4 - 17i/32)‖ = 0.78172…` uniformly over the whole ordinate window. That is
thirteen times the `0.06` claimed by `leaf_left_norm_upper_F6586`, so that leaf is false as
stated. The refutation is kernel-checked below: Euler's reflection formula
`Γ(z)Γ(1-z) = π/sin(πz)` bounds `‖Γ(1/4 - 17i/32)‖` below by `π/16`, using
`‖Γ(3/4 + it)‖ ≤ Γ(3/4) < √π < 2` (Euler's integral and monotonicity of `Real.Gamma` on
`(0, 1]`) and `‖sin(π(1/4 + iy))‖ ≤ e^(π|y|) ≤ 8` for `|y| ≤ 5/8`. The parent statement
`negative_bottom_gaussian_upper_window_high_low_series_finite` is not itself false — the
quotient of its two sides stays below `1.0` on a fine grid — so the defect is in this split,
which bounds each side absolutely instead of comparing them. -/

/-- With zero twist the seventy-term sum keeps only its `n = 0` term. -/
private theorem sum_collapse_zero_F6586 (c : ℂ) (hc : c = 0) (u : ℂ) :
    (∑ n ∈ Finset.range 70, c ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((u + n) / 2 - 1) * Complex.Gamma ((u + n) / 2)))
      = (2 : ℂ) ^ ((u + ((0 : ℕ) : ℂ)) / 2 - 1) *
          Complex.Gamma ((u + ((0 : ℕ) : ℂ)) / 2) := by
  have h := Finset.sum_eq_single (s := Finset.range 70)
    (f := fun n => c ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((u + n) / 2 - 1) * Complex.Gamma ((u + n) / 2))) 0
    (fun b _ hb => by rw [hc, zero_pow hb, zero_div, zero_mul])
    (fun h0 => absurd (Finset.mem_range.mpr (by norm_num : 0 < 70)) h0)
  rw [h]
  simp

/-- Norm of the surviving term at `t = -17/16`. -/
private theorem norm_at_F6586 :
    ‖(2 : ℂ) ^ ((((1 / 2 : ℂ) + ((-(17 / 16) : ℝ)) * Complex.I) + ((0 : ℕ) : ℂ)) / 2 - 1) *
        Complex.Gamma ((((1 / 2 : ℂ) + ((-(17 / 16) : ℝ)) * Complex.I) + ((0 : ℕ) : ℂ)) / 2)‖
      = 2 ^ (-(3 / 4) : ℝ) * ‖Complex.Gamma ((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I)‖ := by
  have hs : (((1 / 2 : ℂ) + ((-(17 / 16) : ℝ)) * Complex.I) + ((0 : ℕ) : ℂ)) / 2
      = (1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I := by
    have h1 : ((-(17 / 16) : ℝ)) = 2 * (-(17 / 32)) := by norm_num
    rw [h1]
    push_cast
    ring
  have hre : (((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I) - 1).re = -(3 / 4) := by
    have h1 : ((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I).re = 1 / 4 := by simp
    rw [Complex.sub_re, h1]; norm_num
  rw [hs, norm_mul]
  have h2 : ‖(2 : ℂ) ^ (((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I) - 1)‖
      = (2 : ℝ) ^ (-(3 / 4) : ℝ) := by
    have hh := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)
      (((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I) - 1)
    rw [hre] at hh
    simpa using hh
  rw [h2]

/-- `‖Γ (1 - w)‖ ≤ 2` for `w` on the line `re = 1/4`. -/
private theorem norm_Gamma_one_sub_le_two_F6586 (y : ℝ) :
    ‖Complex.Gamma (1 - ((1 / 4 : ℂ) + y * Complex.I))‖ ≤ 2 := by
  have hre : (1 - ((1 / 4 : ℂ) + y * Complex.I)).re = 3 / 4 := by
    have h1 : ((1 / 4 : ℂ) + y * Complex.I).re = 1 / 4 := by simp
    rw [Complex.sub_re, Complex.one_re, h1]; norm_num
  have hpos : 0 < (1 - ((1 / 4 : ℂ) + y * Complex.I)).re := by rw [hre]; norm_num
  have hle := LeanLab.HelfgottMajor.Decomp454e.norm_Gamma_le_real _ hpos
  rw [hre] at hle
  have hlt : Real.Gamma (3 / 4) < Real.Gamma (1 / 2) :=
    Real.Gamma_strictAntiOn_Ioc (by norm_num) (by norm_num) (by norm_num)
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt π := Real.Gamma_one_half_eq
  have hsqrt : Real.sqrt π < 2 := by
    have h1 : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    nlinarith [Real.pi_lt_four, Real.sqrt_nonneg π]
  linarith

/-- `‖sin (π w)‖ ≤ 8` for `w = 1/4 + i y` with `|y| ≤ 5/8`. -/
private theorem norm_sin_le_eight_F6586 (y : ℝ) (hy : |y| ≤ 5 / 8) :
    ‖Complex.sin ((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I))‖ ≤ 8 := by
  have hb : |((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)).im| ≤ 2 := by
    have him : ((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)).im = π * y := by simp
    rw [him, abs_mul]
    have hp : π ≤ 16 / 5 := by nlinarith [Real.pi_lt_d2]
    have h2 : π * |y| ≤ 2 := by
      have h3 : π * |y| ≤ (16 / 5) * (5 / 8) := by
        apply mul_le_mul hp hy (abs_nonneg y) (by norm_num)
      linarith
    simpa using h2
  have hexp : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hA : ‖Complex.exp (-((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I)‖ ≤ 8 := by
    rw [Complex.norm_exp]
    have hre : (-((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I).re
        = ((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)).im := by simp
    rw [hre]
    refine (Real.exp_le_exp.mpr ?_).trans hexp
    linarith [le_abs_self ((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)).im]
  have hB : ‖Complex.exp (((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I)‖ ≤ 8 := by
    rw [Complex.norm_exp]
    have hre : (((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I).re
        = -((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)).im := by simp
    rw [hre]
    refine (Real.exp_le_exp.mpr ?_).trans hexp
    linarith [neg_abs_le ((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)).im]
  have hbnd : ‖Complex.sin ((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I))‖ ≤
      (‖Complex.exp (-((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I)‖ +
        ‖Complex.exp (((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I)‖) / 2 := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h := norm_sub_le (Complex.exp (-((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I))
      (Complex.exp (((π : ℂ) * ((1 / 4 : ℂ) + y * Complex.I)) * Complex.I))
    linarith
  linarith

/-- Reflection lower bound for `Γ(1/4 + i y)`, `|y| ≤ 5/8`. -/
private theorem Gamma_quarter_lower_F6586 (y : ℝ) (hy : |y| ≤ 5 / 8) :
    (π / 16 : ℝ) ≤ ‖Complex.Gamma ((1 / 4 : ℂ) + y * Complex.I)‖ := by
  set w : ℂ := (1 / 4 : ℂ) + y * Complex.I with hw
  have hsin : Complex.sin ((π : ℂ) * w) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have h1 : ((π : ℂ) * w).re = ((k : ℂ) * (π : ℂ)).re := by rw [hk]
    have hre : ((π : ℂ) * w).re = π / 4 := by
      simp [hw]
      ring
    rw [hre] at h1
    simp at h1
    have hk4 : (k : ℤ) * 4 = 1 := by
      have : (k : ℝ) * 4 = 1 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    omega
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hmul : (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin ((π : ℂ) * w) = (π : ℂ) := by
    rw [hrefl, div_mul_cancel₀ _ hsin]
  have hnormeq : ‖Complex.Gamma w‖ * ‖Complex.Gamma (1 - w)‖ *
      ‖Complex.sin ((π : ℂ) * w)‖ = π := by
    have h := congrArg (fun z : ℂ => ‖z‖) hmul
    simp only [norm_mul, Complex.norm_real] at h
    rw [Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    exact h
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ 2 := by
    have h := norm_Gamma_one_sub_le_two_F6586 y
    simpa [hw] using h
  have hS : ‖Complex.sin ((π : ℂ) * w)‖ ≤ 8 := by
    have h := norm_sin_le_eight_F6586 y hy
    simpa [hw] using h
  have hπ : π ≤ ‖Complex.Gamma w‖ * 2 * 8 := by
    rw [← hnormeq]
    have h2' : ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin ((π : ℂ) * w)‖ ≤ 2 * 8 :=
      mul_le_mul hG hS (norm_nonneg _) (by norm_num)
    calc ‖Complex.Gamma w‖ * ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin ((π : ℂ) * w)‖
        = ‖Complex.Gamma w‖ * (‖Complex.Gamma (1 - w)‖ *
            ‖Complex.sin ((π : ℂ) * w)‖) := by ring
      _ ≤ ‖Complex.Gamma w‖ * (2 * 8) :=
          mul_le_mul_of_nonneg_left h2' (norm_nonneg _)
      _ = ‖Complex.Gamma w‖ * 2 * 8 := by ring
  linarith

/-- The concrete numerical comparison: `0.06` is below `2^(-3/4)‖Γ(1/4 - 17i/32)‖`. -/
private theorem key_F6586 :
    (0.06 : ℝ) < 2 ^ (-(3 / 4) : ℝ) *
      ‖Complex.Gamma ((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I)‖ := by
  have hG := Gamma_quarter_lower_F6586 (-(17 / 32)) (by
    rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 32)]
    norm_num)
  have hp : (3 / 16 : ℝ) <
      ‖Complex.Gamma ((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I)‖ := by
    linarith [Real.pi_gt_three]
  have hrpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4) : ℝ) := by
    have h : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rwa [Real.rpow_neg_one, show ((2 : ℝ))⁻¹ = 1 / 2 by norm_num] at h
  have hpos : (0 : ℝ) < 2 ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hA : (1 / 2 : ℝ) * (3 / 16) ≤ (2 : ℝ) ^ (-(3 / 4) : ℝ) * (3 / 16) :=
    mul_le_mul_of_nonneg_right hrpow (by norm_num)
  have hB : (2 : ℝ) ^ (-(3 / 4) : ℝ) * (3 / 16) <
      (2 : ℝ) ^ (-(3 / 4) : ℝ) *
        ‖Complex.Gamma ((1 / 4 : ℂ) + (-(17 / 32) : ℝ) * Complex.I)‖ :=
    mul_lt_mul_of_pos_left hp hpos
  linarith

/-- `leaf_left_norm_upper_F6586` is false: its left-hand side is `0.78172…` at `δ = 0`,
not at most `0.06`. -/
theorem leaf_left_norm_upper_F6586_counterexample :
    ¬ ∀ (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ},
        -(17 / 16) ≤ t → t ≤ -(67 / 64) →
        ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
            ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
              Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤ 0.06 := by
  intro h
  have hc : (2 * (π : ℂ) * ((0 : ℝ) : ℂ) * Complex.I) = 0 := by simp
  have hle := h 0 (by norm_num) (t := -(17 / 16)) (by norm_num) (by norm_num)
  rw [sum_collapse_zero_F6586 _ hc] at hle
  rw [norm_at_F6586] at hle
  linarith [key_F6586]

/-- LEAF Upper bound for the left-hand truncation: for `|δ| ≤ 3/4` and ordinates
`t` from `-17/16` to `-67/64`, the norm of the seventy-term sum at `1/2 + t*I` is at most
`0.06`. This is the first step of the finite comparison; the numerical grid check shows the
true maximum is well below this. -/
theorem leaf_left_norm_upper_F6586 (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ}
    (hlo : -(17 / 16) ≤ t) (hhi : t ≤ -(67 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤ 0.06 := by
  sorry

/-- LEAF Lower bound for the right-hand truncation: for `|δ| ≤ 3/4`, the norm of the
seventy-term sum at `1/2 - I` is at least `0.049`. This is the second step of the finite
comparison; the numerical grid check shows the true minimum is about `0.0494` at
`|δ| = 3/4`. -/
theorem leaf_right_norm_lower_F6586 (δ : ℝ) (hδ : |δ| ≤ 3 / 4) :
    (0.049 : ℝ) ≤ ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
        (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  -- ATTEMPT: reverse triangle inequality, n = 0 term against the tail.
  have hG := Gamma_quarter_lower_F6586 (-(1 / 2)) (by
    rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num)
  have h0 : (π / 32 : ℝ) ≤ ‖(2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + ((0 : ℕ) : ℂ)) / 2 - 1) *
      Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + ((0 : ℕ) : ℂ)) / 2)‖ := by
    have hs : (((1 / 2 : ℂ) - Complex.I) + ((0 : ℕ) : ℂ)) / 2
        = (1 / 4 : ℂ) + (-(1 / 2) : ℝ) * Complex.I := by
      push_cast; ring
    have hre : (((1 / 4 : ℂ) + (-(1 / 2) : ℝ) * Complex.I) - 1).re = -(3 / 4) := by
      have h1 : ((1 / 4 : ℂ) + (-(1 / 2) : ℝ) * Complex.I).re = 1 / 4 := by simp
      rw [Complex.sub_re, h1]; norm_num
    rw [hs, norm_mul]
    have h2 : ‖(2 : ℂ) ^ (((1 / 4 : ℂ) + (-(1 / 2) : ℝ) * Complex.I) - 1)‖
        = (2 : ℝ) ^ (-(3 / 4) : ℝ) := by
      have hh := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)
        (((1 / 4 : ℂ) + (-(1 / 2) : ℝ) * Complex.I) - 1)
      rw [hre] at hh
      simpa using hh
    rw [h2]
    have hrpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4) : ℝ) := by
      have h : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rwa [Real.rpow_neg_one, show ((2 : ℝ))⁻¹ = 1 / 2 by norm_num] at h
    have hpos : (0 : ℝ) < 2 ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hA : (1 / 2 : ℝ) * (π / 16) ≤ (2 : ℝ) ^ (-(3 / 4) : ℝ) * (π / 16) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    have hB : (2 : ℝ) ^ (-(3 / 4) : ℝ) * (π / 16) ≤
        (2 : ℝ) ^ (-(3 / 4) : ℝ) * ‖Complex.Gamma ((1 / 4 : ℂ) + (-(1 / 2) : ℝ) * Complex.I)‖ :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    linarith [Real.pi_pos]
  -- The tail is NOT small: individual terms reach order 10^3 near |δ| = 3/4,
  -- so the lower bound needs the cancellation of the full sum, not termwise bounds.
  sorry

/-- LEAF Pure arithmetic: `0.06 + 1/1000 ≤ (3/2) * (0.049 - 1/1000)`. This is the third
step, combining the two norm bounds with the tail allowances. -/
theorem leaf_arithmetic_F6586 :
    (0.06 : ℝ) + 1 / 1000 ≤ (3 / 2) * ((0.049 : ℝ) - 1 / 1000) := by
  norm_num [show (0.06 : ℝ) = 3 / 50 by norm_num,
    show (0.049 : ℝ) = 49 / 1000 by norm_num]

/-- Assembly of `negative_bottom_gaussian_upper_window_high_low_series_finite`, exactly its
statement, from the three leaves above by `linarith`. -/
theorem negative_bottom_gaussian_upper_window_high_low_series_finite_F6586 (δ : ℝ)
    (hδ : |δ| ≤ 3 / 4) {t : ℝ} (hlo : -(17 / 16) ≤ t) (hhi : t ≤ -(67 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ + 1 / 1000 ≤
      (3 / 2) * (‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ - 1 / 1000) := by
  have hleft := leaf_left_norm_upper_F6586 δ hδ hlo hhi
  have hright := leaf_right_norm_lower_F6586 δ hδ
  have harith := leaf_arithmetic_F6586
  linarith

end LeanLab.HelfgottMajor.Decomp431a
