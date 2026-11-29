import Mathlib
import LeanLab.HelfgottMajor.Prep1122BinetSplit

/-!
# Split of `BookZeroS1127d.digamma_stirling6`, burst-20261129, S1, unit S1-06

Source: Helfgott, book draft Part I, page 73, Stirling 3.41 in its differentiated form, the
Stirling series for digamma, DLMF 5.11.2; the remainder from Binet's second formula DLMF 5.9.15,
compare Whittaker and Watson 12.31 to 12.33.

Route. Binet's second formula, PROVED in `Prep1122BinetSplit.binet_formula`, gives
`ψ z = log z - 1/(2z) - 2 ∫₀^∞ t dt / ((t² + z²)(e^{2πt} - 1))`, and Mathlib defines
`Complex.digamma = logDeriv Complex.Gamma`. The exact identity
`t/(t² + z²) = t/z² - t³/z⁴ + t⁵/z⁶ - t⁷/(z⁶ (t² + z²))`, PROVED here as
`binet_kernel_expand`, and the Planck moments DLMF 24.7.2,
`∫₀^∞ t^{2k-1}/(e^{2πt} - 1) dt = |B_{2k}|/(4k)`, that is 1/24, 1/240, 1/504, turn the Binet
integral into `1/(24 z²) - 1/(240 z⁴) + 1/(504 z⁶) - R z` with
`R z = ∫₀^∞ t⁷ dt / (z⁶ (t² + z²)(e^{2πt} - 1))`. The parent remainder is then exactly `-2 R z`,
and `remainder_bound` bounds it at `z = 1/4 + i s`, `s ≥ 7`, by the pointwise weight
`s²/|t² + z²| ≤ 1.03 + 8 t⁴/s³` and the moments `∫ t⁷/(e^{2πt} - 1) ≤ 1/(48π²)`,
`∫ t¹¹/(e^{2πt} - 1) ≤ 165/(16π⁶)`, from `ζ(8), ζ(12) ≤ ζ(6) = π⁶/945` and `π > 3.14`.
All pieces are PROVED; the file has no sorry, so `digamma_stirling6_of` is PROVED.

mpmath, 30 digits: `‖2 R z‖ s⁸` is 0.004308 at s = 7, 0.004234 at s = 10, 0.004169 at s = 50,
against the bound 0.005; the identity `parent remainder = -2 R z` holds to 1e-31.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6
open Complex MeasureTheory Set Filter Topology

/-- PROVED, step a: the exact finite geometric expansion of the Binet kernel,
`t/(t² + z²) = t/z² - t³/z⁴ + t⁵/z⁶ - t⁷/(z⁶ (t² + z²))`, Whittaker and Watson 12.33. -/
theorem binet_kernel_expand (t : ℝ) (z : ℂ) (hz : z ≠ 0) (hw : (t : ℂ) ^ 2 + z ^ 2 ≠ 0) :
    (t : ℂ) / ((t : ℂ) ^ 2 + z ^ 2) =
      (t : ℂ) / z ^ 2 - (t : ℂ) ^ 3 / z ^ 4 + (t : ℂ) ^ 5 / z ^ 6 -
        (t : ℂ) ^ 7 / (z ^ 6 * ((t : ℂ) ^ 2 + z ^ 2)) := by
  field_simp
  ring

/-- PROVED, step a in the form used by the assembly: the expansion of the Binet integrand,
with the Planck factor `c = e^{2πt} - 1` carried along; true also when `c = 0`. -/
theorem kernel_split (t z c : ℂ) (hz : z ≠ 0) (hw : t ^ 2 + z ^ 2 ≠ 0) :
    t / ((t ^ 2 + z ^ 2) * c) =
      1 / z ^ 2 * (t / c) - 1 / z ^ 4 * (t ^ 3 / c) + 1 / z ^ 6 * (t ^ 5 / c) -
        t ^ 7 / (z ^ 6 * (t ^ 2 + z ^ 2) * c) := by
  by_cases hc : c = 0
  · simp [hc]
  · field_simp
    ring

/-- PROVED, step e: Mathlib's digamma is the logarithmic derivative of Gamma, by definition. -/
theorem logDeriv_Gamma_eq_digamma (z : ℂ) : logDeriv Complex.Gamma z = Complex.digamma z := rfl

/-- PROVED: the Bose integral behind DLMF 24.7.2 and 25.5.1,
`∫₀^∞ tⁿ/(e^{2πt} - 1) dt = n! ζ(n+1)/(2π)^{n+1}`, with `ζ(n+1)` given as the sum `L` of
`1/(k+1)^{n+1}`: expand `1/(e^{2πt} - 1) = Σ_{k ≥ 1} e^{-2πkt}`, integrate termwise with the
Gamma integral. Adapted from `integral_t_div_exp_two_pi_sub_one` in
`SPLIT_S3_digamma_binet_three_halves_le`, the case n = 1. -/
theorem planck_moment_gen (n : ℕ) (L : ℝ)
    (hL : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (n + 1)) L) :
    ∫ t in Ioi (0 : ℝ), t ^ n / (Real.exp (2 * Real.pi * t) - 1) =
      (Nat.factorial n : ℝ) * L / (2 * Real.pi) ^ (n + 1) := by
  set c : ℝ := 2 * Real.pi with hc
  have hc0 : 0 < c := by positivity
  set F : ℕ → ℝ → ℝ := fun k t => t ^ n * Real.exp (-((c * ((k : ℝ) + 1)) * t)) with hF
  have hval : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), F k t =
      (Nat.factorial n : ℝ) / (c * ((k : ℝ) + 1)) ^ (n + 1) := by
    intro k
    have hr : 0 < c * ((k : ℝ) + 1) := by positivity
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
    have e1 : ∀ t : ℝ, t ^ (((n : ℝ) + 1) - 1) = t ^ n := fun t => by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have hG : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := Real.Gamma_nat_eq_factorial n
    simp only [e1, hG] at h
    simp only [hF]
    rw [h, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow,
      one_pow, div_mul_eq_mul_div, one_mul]
  have hint : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := by
    intro k
    refine Integrable.of_integral_ne_zero ?_
    rw [hval k]
    have : 0 < c * ((k : ℝ) + 1) := by positivity
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hnorm : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
      (Nat.factorial n : ℝ) / (c * ((k : ℝ) + 1)) ^ (n + 1) := by
    intro k
    rw [← hval k]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    simp only [hF]
    exact Real.norm_of_nonneg (by positivity)
  have hS : HasSum (fun k : ℕ => (Nat.factorial n : ℝ) / (c * ((k : ℝ) + 1)) ^ (n + 1))
      ((Nat.factorial n : ℝ) * L / c ^ (n + 1)) := by
    have := hL.mul_left ((Nat.factorial n : ℝ) / c ^ (n + 1))
    convert this using 1
    · funext k
      have : 0 < (k : ℝ) + 1 := by positivity
      rw [mul_pow]; field_simp
    · ring
  have hsum : Summable fun k : ℕ => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    simp only [hnorm]; exact hS.summable
  have hmain := integral_tsum_of_summable_integral_norm hint hsum
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ∑' k : ℕ, F k t = t ^ n / (Real.exp (c * t) - 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set r : ℝ := Real.exp (-(c * t)) with hrdef
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      rw [hrdef, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hterm : ∀ k : ℕ, F k t = (t ^ n * r) * r ^ k := by
      intro k
      simp only [hF, hrdef]
      rw [← Real.exp_nat_mul, mul_assoc (t ^ n), ← Real.exp_add]
      congr 2; ring
    have hrinv : r * Real.exp (c * t) = 1 := by
      rw [hrdef, ← Real.exp_add]; simp
    have hE : 0 < Real.exp (c * t) - 1 := by
      have : 1 < Real.exp (c * t) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    simp only [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have h1r : 0 < 1 - r := by linarith
    have h1e : (1 - r) * Real.exp (c * t) = Real.exp (c * t) - 1 := by
      linear_combination (-1 : ℝ) * hrinv
    rw [eq_div_iff hE.ne']
    calc t ^ n * r * (1 - r)⁻¹ * (Real.exp (c * t) - 1)
        = t ^ n * r * (1 - r)⁻¹ * ((1 - r) * Real.exp (c * t)) := by rw [h1e]
      _ = t ^ n * (r * Real.exp (c * t)) := by
        have := h1r.ne'
        field_simp
      _ = t ^ n := by rw [hrinv, mul_one]
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, ← hmain]
  simp only [hval]
  rw [hS.tsum_eq]

/-- PROVED: `bernoulli' 6 = 1/42`, from the defining recursion, Mathlib `bernoulli'_def`. -/
theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_four, h5, c2, c3, c4, c5]

/-- PROVED: `ζ(6) = π⁶/945` as a sum over the positive integers, from Mathlib `hasSum_zeta_nat`
at k = 3 and `bernoulli'_six`. -/
theorem hasSum_zeta_six : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 6) (Real.pi ^ 6 / 945) := by
  convert hasSum_zeta_nat (k := 3) (by norm_num) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_one_sub_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six]
  simp [Nat.factorial]; ring

/-- PROVED, formerly a LEAF: Planck moment DLMF 24.7.2 at n = 1, the first Bernoulli moment of
the Binet kernel: `∫₀^∞ t/(e^{2πt} - 1) dt = |B₂|/4 = 1/24`, from `planck_moment_gen` and
`ζ(2) = π²/6`, Mathlib `hasSum_zeta_two`. -/
theorem planck_moment_one :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) - 1) = 1 / 24 := by
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (1 + 1)) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have h := planck_moment_gen 1 _ hz
  simp only [pow_one] at h
  rw [h]
  have := Real.pi_pos
  simp [Nat.factorial]
  field_simp
  ring

/-- PROVED, formerly a LEAF: Planck moment DLMF 24.7.2 at n = 2:
`∫₀^∞ t³/(e^{2πt} - 1) dt = |B₄|/8 = 1/240`, from `planck_moment_gen` and `ζ(4) = π⁴/90`,
Mathlib `hasSum_zeta_four`. -/
theorem planck_moment_two :
    ∫ t in Ioi (0 : ℝ), t ^ 3 / (Real.exp (2 * Real.pi * t) - 1) = 1 / 240 := by
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (3 + 1)) (Real.pi ^ 4 / 90) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simpa using h
  rw [planck_moment_gen 3 _ hz]
  have := Real.pi_pos
  simp [Nat.factorial]
  field_simp
  ring

/-- PROVED, formerly a LEAF: Planck moment DLMF 24.7.2 at n = 3:
`∫₀^∞ t⁵/(e^{2πt} - 1) dt = |B₆|/12 = 1/504`, from `planck_moment_gen` and `ζ(6) = π⁶/945`,
`hasSum_zeta_six` above. -/
theorem planck_moment_three :
    ∫ t in Ioi (0 : ℝ), t ^ 5 / (Real.exp (2 * Real.pi * t) - 1) = 1 / 504 := by
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (5 + 1)) (Real.pi ^ 6 / 945) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_six
    simpa using h
  rw [planck_moment_gen 5 _ hz]
  have := Real.pi_pos
  simp [Nat.factorial]
  field_simp
  ring

/-- PROVED, formerly a LEAF: convergence of the Planck moments DLMF 24.7.2, step c: for `n ≥ 1`,
`t^n/(e^{2πt} - 1)` is integrable on `(0, ∞)`. It is at most
`t^{n-1} e^{-πt}/(2π)`, since `e^{2x} - 1 ≥ 2x e^x`. -/
theorem planck_integrable (n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ => t ^ n / (Real.exp (2 * Real.pi * t) - 1)) (Ioi 0) := by
  have hs : (-1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdom : IntegrableOn (fun t : ℝ => (1 / (2 * Real.pi)) *
      (t ^ ((n - 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos Real.pi_pos).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((measurable_id.pow_const n).div ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.sub_const 1)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.rpow_one, Real.rpow_natCast]
    set x : ℝ := Real.pi * t with hx
    have hx0 : 0 < x := by positivity
    have hsinh : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx0.le
    have hexp2 : Real.exp (2 * Real.pi * t) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; congr 1; rw [hx]; ring
    have hinv : Real.exp (-Real.pi * t) * Real.exp x = 1 := by
      rw [← Real.exp_add, hx]; simp
    have hkey : 2 * x * Real.exp x ≤ Real.exp (2 * Real.pi * t) - 1 := by
      rw [hexp2]
      have hs : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
      have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have hp : 0 < Real.exp x := Real.exp_pos x
      nlinarith
    have he : 0 < Real.exp (2 * Real.pi * t) - 1 := by
      have : 0 < 2 * x * Real.exp x := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos ht0 n) he), div_le_iff₀ he]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hxt : x / Real.pi = t := by rw [hx]; field_simp
    have h2 : 1 / (2 * Real.pi) * (t ^ (n - 1) * Real.exp (-Real.pi * t)) *
        (2 * x * Real.exp x) = t ^ n := by
      have e : 1 / (2 * Real.pi) * (t ^ (n - 1) * Real.exp (-Real.pi * t)) *
          (2 * x * Real.exp x) =
          (Real.exp (-Real.pi * t) * Real.exp x) * (t ^ (n - 1) * (x / Real.pi)) := by
        field_simp
      rw [e, hinv, one_mul, hxt, ← pow_succ, Nat.sub_add_cancel hn]
    have h3 : 0 ≤ 1 / (2 * Real.pi) * (t ^ (n - 1) * Real.exp (-Real.pi * t)) := by positivity
    calc t ^ n = _ := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hkey h3

/-- PROVED, formerly a LEAF: convergence of the Binet remainder integral at `z = 1/4 + i s`,
step c, Whittaker and Watson 12.33: `t⁷/(z⁶ (t² + z²)(e^{2πt} - 1))` is integrable on `(0, ∞)`. The
imaginary part of `t² + z²` is `s/2`, so the integrand is at most `2 t⁷/(s⁷ (e^{2πt} - 1))`,
integrable by `planck_integrable 7`. -/
theorem remainder_integrable {s : ℝ} (hs : 7 ≤ s) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))) (Ioi 0) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hdom : IntegrableOn (fun t : ℝ => (2 / s ^ 7) *
      (t ^ 7 / (Real.exp (2 * Real.pi * t) - 1))) (Ioi 0) :=
    (planck_integrable 7 (by norm_num)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set z : ℂ := 1 / 4 + (s : ℂ) * I with hzdef
    have hzim : z.im = s := by rw [hzdef]; simp
    have hwim : ((t : ℂ) ^ 2 + z ^ 2).im = s / 2 := by
      rw [hzdef]; simp [pow_two]; ring
    have hzn : s ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      rw [hzim, abs_of_pos hs0] at this; exact this
    have hwn : s / 2 ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
      have := Complex.abs_im_le_norm ((t : ℂ) ^ 2 + z ^ 2)
      rw [hwim, abs_of_pos (by positivity)] at this; exact this
    have he : 0 < Real.exp (2 * Real.pi * t) - 1 := by
      have h0 : 0 < 2 * Real.pi * t := by positivity
      have := Real.add_one_le_exp (2 * Real.pi * t)
      linarith
    have hc : ((Real.exp (2 * Real.pi * t) : ℂ) - 1) =
        ((Real.exp (2 * Real.pi * t) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos he]
    have hA : s ^ 7 / 2 ≤ ‖z‖ ^ 6 * ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
      have h6 : s ^ 6 ≤ ‖z‖ ^ 6 := pow_le_pow_left₀ hs0.le hzn 6
      calc s ^ 7 / 2 = s ^ 6 * (s / 2) := by ring
        _ ≤ _ := mul_le_mul h6 hwn (by positivity) (by positivity)
    have hA0 : 0 < s ^ 7 / 2 := by positivity
    have hB : 0 < ‖z‖ ^ 6 * ‖(t : ℂ) ^ 2 + z ^ 2‖ := lt_of_lt_of_le hA0 hA
    rw [div_le_iff₀ (mul_pos hB he)]
    generalize Real.exp (2 * Real.pi * t) - 1 = E at he ⊢
    generalize ‖z‖ ^ 6 * ‖(t : ℂ) ^ 2 + z ^ 2‖ = A at hA hB ⊢
    have hE0 : E ≠ 0 := he.ne'
    have hs7 : s ^ 7 ≠ 0 := by positivity
    calc t ^ 7 = (t ^ 7 / E) * (2 / s ^ 7) * (s ^ 7 / 2 * E) := by
          field_simp
      _ ≤ (t ^ 7 / E) * (2 / s ^ 7) * (A * E) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hA he.le
      _ = 2 / s ^ 7 * (t ^ 7 / E) * (A * E) := by ring

/-- PROVED: the weight bound for `1/|t² + z²|` at `z = 1/4 + i s`, `s ≥ 7`, step d:
`s² ≤ ‖t² + z²‖ (1.03 + 8 t⁴/s³)`. For `t² ≤ s²/2` from `‖t² + z²‖ ≥ s² - t² - 1/16`, else from
`‖t² + z²‖ ≥ s/2`. -/
theorem remainder_weight {s : ℝ} (hs : 7 ≤ s) (t : ℝ) :
    s ^ 2 ≤ ‖(t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2‖ * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3) := by
  have hs0 : 0 < s := by linarith
  set w : ℂ := (t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2 with hwdef
  have hwim : w.im = s / 2 := by rw [hwdef]; simp [pow_two]; ring
  have hwre : w.re = t ^ 2 + 1 / 16 - s ^ 2 := by rw [hwdef]; simp [pow_two]; ring
  have hN1 : s / 2 ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    rw [hwim, abs_of_pos (by positivity)] at this; exact this
  have hN2 : s ^ 2 - t ^ 2 - 1 / 16 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    rw [hwre] at this
    have := neg_abs_le (t ^ 2 + 1 / 16 - s ^ 2)
    linarith
  set u : ℝ := t ^ 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hs3 : 0 < s ^ 3 := by positivity
  rcases le_or_gt u (s ^ 2 / 2) with h | h
  · set D : ℝ := s ^ 2 - u - 1 / 16 with hD
    have hD4 : s ^ 2 / 4 ≤ D := by rw [hD]; nlinarith
    have hinner : 0 ≤ 2 * u ^ 2 - 103 / 100 * s * u + 3 / 100 * s ^ 3 - 103 / 1600 * s := by
      have h7 : 0 ≤ s - 7 := by linarith
      nlinarith [sq_nonneg (u - 103 / 400 * s), sq_nonneg (s - 7), mul_nonneg h7 h7,
        mul_nonneg (mul_nonneg h7 h7) hs0.le, mul_nonneg h7 hs0.le]
    have hkey : s ^ 5 ≤ D * (103 / 100 * s ^ 3 + 8 * u ^ 2) := by
      have e : D * (103 / 100 * s ^ 3 + 8 * u ^ 2) - s ^ 5 =
          3 / 100 * s ^ 5 - 103 / 100 * s ^ 3 * u - 103 / 1600 * s ^ 3 + 8 * u ^ 2 * D := by
        rw [hD]; ring
      have h8 : 2 * u ^ 2 * s ^ 2 ≤ 8 * u ^ 2 * D := by
        have : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have hprod : 0 ≤ s ^ 2 * (2 * u ^ 2 - 103 / 100 * s * u + 3 / 100 * s ^ 3 - 103 / 1600 * s) :=
        mul_nonneg (sq_nonneg s) hinner
      nlinarith
    have hDpos : 0 < D := by nlinarith
    have hW : 0 ≤ 103 / 100 + 8 * u ^ 2 / s ^ 3 := by positivity
    calc s ^ 2 = s ^ 5 / s ^ 3 := by field_simp
      _ ≤ D * (103 / 100 * s ^ 3 + 8 * u ^ 2) / s ^ 3 := by gcongr
      _ = D * (103 / 100 + 8 * u ^ 2 / s ^ 3) := by field_simp
      _ ≤ ‖w‖ * (103 / 100 + 8 * u ^ 2 / s ^ 3) := by gcongr
  · have hW : 2 * s ≤ 103 / 100 + 8 * u ^ 2 / s ^ 3 := by
      have hu2 : s ^ 4 / 4 ≤ u ^ 2 := by nlinarith
      have : 2 * s = 8 * (s ^ 4 / 4) / s ^ 3 := by field_simp; ring
      rw [this]
      have : 8 * (s ^ 4 / 4) / s ^ 3 ≤ 8 * u ^ 2 / s ^ 3 := by gcongr
      linarith
    calc s ^ 2 = s / 2 * (2 * s) := by ring
      _ ≤ ‖w‖ * (103 / 100 + 8 * u ^ 2 / s ^ 3) := by
        apply mul_le_mul hN1 hW (by positivity) (norm_nonneg _)

/-- PROVED: the Planck moment `∫₀^∞ t⁷/(e^{2πt} - 1) dt = 7! ζ(8)/(2π)⁸`, DLMF 24.7.2 at n = 4,
is at most `1/(48 π²)`, from `ζ(8) ≤ ζ(6) = π⁶/945`. -/
theorem planck_moment_seven_le :
    ∫ t in Ioi (0 : ℝ), t ^ 7 / (Real.exp (2 * Real.pi * t) - 1) ≤ 1 / (48 * Real.pi ^ 2) := by
  have hz6 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 6) (Real.pi ^ 6 / 945) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_six
    simpa using h
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ^ (7 + 1) ≤ 1 / ((k : ℝ) + 1) ^ 6 := by
    intro k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (7 + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle hz6.summable
  have hL := hasSum_le hle hsum.hasSum hz6
  rw [planck_moment_gen 7 _ hsum.hasSum]
  have hpi := Real.pi_pos
  have hf : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hf]
  calc 5040 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (7 + 1)) / (2 * Real.pi) ^ (7 + 1)
      ≤ 5040 * (Real.pi ^ 6 / 945) / (2 * Real.pi) ^ (7 + 1) := by gcongr
    _ = 1 / (48 * Real.pi ^ 2) := by field_simp; ring

/-- PROVED: the Planck moment `∫₀^∞ t¹¹/(e^{2πt} - 1) dt = 11! ζ(12)/(2π)¹²`, DLMF 24.7.2 at
n = 6, is at most `165/(16 π⁶)`, from `ζ(12) ≤ ζ(6) = π⁶/945`. -/
theorem planck_moment_eleven_le :
    ∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1) ≤ 165 / (16 * Real.pi ^ 6) := by
  have hz6 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 6) (Real.pi ^ 6 / 945) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_six
    simpa using h
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ^ (11 + 1) ≤ 1 / ((k : ℝ) + 1) ^ 6 := by
    intro k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (11 + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle hz6.summable
  have hL := hasSum_le hle hsum.hasSum hz6
  rw [planck_moment_gen 11 _ hsum.hasSum]
  have hpi := Real.pi_pos
  have hf : (Nat.factorial 11 : ℝ) = 39916800 := by norm_num [Nat.factorial]
  rw [hf]
  calc 39916800 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (11 + 1)) / (2 * Real.pi) ^ (11 + 1)
      ≤ 39916800 * (Real.pi ^ 6 / 945) / (2 * Real.pi) ^ (11 + 1) := by gcongr
    _ = 165 / (16 * Real.pi ^ 6) := by field_simp; ring

/-- PROVED, formerly a LEAF: the remainder of the Stirling series for digamma, step d,
Whittaker and Watson 12.33 and DLMF 5.11.2 with the Binet remainder: at `z = 1/4 + i s`, `s ≥ 7`,
`‖2 ∫₀^∞ t⁷ dt / (z⁶ (t² + z²)(e^{2πt} - 1))‖ ≤ 0.005/s⁸`. Was class HARD, true but tight;
`|t² + z²| ≥ s/2` always and `≥ s² - t² - 1/16` for `t < s`, the mass of `t⁷/(e^{2πt} - 1)`,
total `|B₈|/16 = 1/480`, sits near t = 1, so the leading constant is `2/480 ≈ 0.0042`.
mpmath: the left side times `s⁸` is 0.004308 at s = 7 and 0.004234 at s = 10.
Proof: `s² ≤ ‖t² + z²‖ (1.03 + 8 t⁴/s³)`, `remainder_weight`, and the moment bounds
`planck_moment_seven_le`, `planck_moment_eleven_le` from `ζ(8), ζ(12) ≤ ζ(6)` and `π > 3.14`. -/
theorem remainder_bound {s : ℝ} (hs : 7 ≤ s) :
    ‖2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖ ≤ 0.005 / s ^ 8 := by
  have hs0 : (0 : ℝ) < s := by linarith
  set g : ℝ → ℝ := fun t => 1 / s ^ 8 * (103 / 100 * (t ^ 7 / (Real.exp (2 * Real.pi * t) - 1)) +
    8 / s ^ 3 * (t ^ 11 / (Real.exp (2 * Real.pi * t) - 1))) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    (((planck_integrable 7 (by norm_num)).const_mul _).add
      ((planck_integrable 11 (by norm_num)).const_mul _)).const_mul _
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖ ≤ g t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hW := remainder_weight hs t
    set z : ℂ := 1 / 4 + (s : ℂ) * I with hzdef
    have hzim : z.im = s := by rw [hzdef]; simp
    have hzn : s ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      rw [hzim, abs_of_pos hs0] at this; exact this
    have he : 0 < Real.exp (2 * Real.pi * t) - 1 := by
      have h0 : 0 < 2 * Real.pi * t := by positivity
      have := Real.add_one_le_exp (2 * Real.pi * t)
      linarith
    have hc : ((Real.exp (2 * Real.pi * t) : ℂ) - 1) =
        ((Real.exp (2 * Real.pi * t) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos he]
    have h6 : s ^ 6 ≤ ‖z‖ ^ 6 := pow_le_pow_left₀ hs0.le hzn 6
    have hN0 : 0 < ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
      have : 0 < s ^ 2 := by positivity
      have hWp : 0 < 103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3 := by positivity
      by_contra hcon
      push Not at hcon
      have : ‖(t : ℂ) ^ 2 + z ^ 2‖ * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcon hWp.le
      linarith
    have hA0 : 0 < ‖z‖ ^ 6 := lt_of_lt_of_le (by positivity) h6
    rw [div_le_iff₀ (mul_pos (mul_pos hA0 hN0) he)]
    simp only [hg]
    generalize Real.exp (2 * Real.pi * t) - 1 = E at he ⊢
    generalize ‖(t : ℂ) ^ 2 + z ^ 2‖ = N at hN0 hW ⊢
    generalize ‖z‖ ^ 6 = A at hA0 h6 ⊢
    have hE0 : E ≠ 0 := he.ne'
    have hs8 : s ^ 8 ≠ 0 := by positivity
    have hs3 : s ^ 3 ≠ 0 := by positivity
    have e : 1 / s ^ 8 * (103 / 100 * (t ^ 7 / E) + 8 / s ^ 3 * (t ^ 11 / E)) * (A * N * E) =
        t ^ 7 * (A * (N * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3))) / s ^ 8 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    calc t ^ 7 * s ^ 8 = t ^ 7 * (s ^ 6 * s ^ 2) := by ring
      _ ≤ t ^ 7 * (A * (N * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3))) := by gcongr
  have h1 := norm_integral_le_of_norm_le hgi
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hpt))
  have hgv : ∫ t in Ioi (0 : ℝ), g t = 1 / s ^ 8 * (103 / 100 *
      (∫ t in Ioi (0 : ℝ), t ^ 7 / (Real.exp (2 * Real.pi * t) - 1)) +
      8 / s ^ 3 * (∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1))) := by
    simp only [hg]
    rw [integral_const_mul, integral_add ((planck_integrable 7 (by norm_num)).const_mul _)
      ((planck_integrable 11 (by norm_num)).const_mul _), integral_const_mul, integral_const_mul]
  rw [hgv] at h1
  have hM7 := planck_moment_seven_le
  have hM11 := planck_moment_eleven_le
  have hM11n : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have h0 : 0 < 2 * Real.pi * t := by positivity
    have := Real.add_one_le_exp (2 * Real.pi * t)
    have : 0 < Real.exp (2 * Real.pi * t) - 1 := by linarith
    positivity
  generalize (∫ t in Ioi (0 : ℝ), t ^ 7 / (Real.exp (2 * Real.pi * t) - 1)) = M7 at h1 hM7
  generalize (∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1)) = M11 at h1 hM11 hM11n
  have hpi := Real.pi_gt_d2
  have hp2 : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi.le 2
  have hp6 : (3.14 : ℝ) ^ 6 ≤ Real.pi ^ 6 := pow_le_pow_left₀ (by norm_num) hpi.le 6
  have hb7 : 1 / (48 * Real.pi ^ 2) ≤ 1 / (48 * (3.14 : ℝ) ^ 2) := by gcongr
  have hb11 : 165 / (16 * Real.pi ^ 6) ≤ 165 / (16 * (3.14 : ℝ) ^ 6) := by gcongr
  have hs3 : (343 : ℝ) ≤ s ^ 3 := by
    calc (343 : ℝ) = 7 ^ 3 := by norm_num
      _ ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
  have h8s : 8 / s ^ 3 ≤ 8 / 343 := by gcongr
  have hT : 103 / 100 * M7 + 8 / s ^ 3 * M11 ≤ 0.0025 := by
    have h8n : 0 ≤ 8 / s ^ 3 := by positivity
    have hA : 8 / s ^ 3 * M11 ≤ 8 / 343 * (165 / (16 * (3.14 : ℝ) ^ 6)) := by
      calc 8 / s ^ 3 * M11 ≤ 8 / 343 * M11 := mul_le_mul_of_nonneg_right h8s hM11n
        _ ≤ 8 / 343 * (165 / (16 * (3.14 : ℝ) ^ 6)) := by
          apply mul_le_mul_of_nonneg_left (hM11.trans hb11) (by norm_num)
    have hB : 103 / 100 * M7 ≤ 103 / 100 * (1 / (48 * (3.14 : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left (hM7.trans hb7) (by norm_num)
    have hnum : 103 / 100 * (1 / (48 * (3.14 : ℝ) ^ 2)) +
        8 / 343 * (165 / (16 * (3.14 : ℝ) ^ 6)) ≤ 0.0025 := by norm_num
    linarith
  rw [norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hs8 : 0 < s ^ 8 := by positivity
  calc 2 * ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖
      ≤ 2 * (1 / s ^ 8 * (103 / 100 * M7 + 8 / s ^ 3 * M11)) := by linarith
    _ ≤ 2 * (1 / s ^ 8 * 0.0025) := by gcongr
    _ = 0.005 / s ^ 8 := by ring

/-- PROVED from the pieces above: the parent `BookZeroS1127d.digamma_stirling6`, statement copied
character for character. -/
theorem digamma_stirling6_of {s : ℝ} (hs : 7 ≤ s) :
    ‖Complex.log (1 / 4 + (s : ℂ) * I) - 1 / (2 * (1 / 4 + (s : ℂ) * I)) -
      1 / (12 * (1 / 4 + (s : ℂ) * I) ^ 2) + 1 / (120 * (1 / 4 + (s : ℂ) * I) ^ 4) -
      1 / (252 * (1 / 4 + (s : ℂ) * I) ^ 6) - logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)‖ ≤
      0.005 / s ^ 8 := by
  have hR := remainder_bound hs
  have hRi := remainder_integrable hs
  set z : ℂ := 1 / 4 + (s : ℂ) * I with hzdef
  have hzre : 0 < z.re := by rw [hzdef]; simp
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hzre; simp at hzre
  have hw (t : ℝ) : (t : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hs0 : (0 : ℝ) < s := by linarith
    rw [hzdef] at him
    simp [pow_two] at him
    nlinarith
  rw [logDeriv_Gamma_eq_digamma, Prep1122BinetSplit.binet_formula z hzre]
  set E : ℝ → ℝ := fun t => Real.exp (2 * Real.pi * t) - 1 with hE
  have hpt : (fun t : ℝ => (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
      ((Real.exp (2 * Real.pi * t) : ℂ) - 1))) =
      fun t : ℝ => ((1 / z ^ 2) * (((t / E t : ℝ)) : ℂ) -
        (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) +
        (1 / z ^ 6) * (((t ^ 5 / E t : ℝ)) : ℂ) -
        (t : ℂ) ^ 7 / (z ^ 6 * ((t : ℂ) ^ 2 + z ^ 2) *
          ((Real.exp (2 * Real.pi * t) : ℂ) - 1)) := by
    funext t
    simp only [hE, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
    exact kernel_split (t : ℂ) z _ hz0 (hw t)
  have h1 : IntegrableOn (fun t : ℝ => (1 / z ^ 2) * (((t / E t : ℝ)) : ℂ)) (Ioi 0) := by
    have := (planck_integrable 1 le_rfl)
    simp only [pow_one] at this
    exact (this.ofReal).const_mul _
  have h3 : IntegrableOn (fun t : ℝ => (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) (Ioi 0) :=
    ((planck_integrable 3 (by norm_num)).ofReal).const_mul _
  have h5 : IntegrableOn (fun t : ℝ => (1 / z ^ 6) * (((t ^ 5 / E t : ℝ)) : ℂ)) (Ioi 0) :=
    ((planck_integrable 5 (by norm_num)).ofReal).const_mul _
  have h13 : IntegrableOn (fun t : ℝ => (1 / z ^ 2) * (((t / E t : ℝ)) : ℂ) -
      (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) (Ioi 0) := h1.sub h3
  have h135 : IntegrableOn (fun t : ℝ => ((1 / z ^ 2) * (((t / E t : ℝ)) : ℂ) -
      (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) +
        (1 / z ^ 6) * (((t ^ 5 / E t : ℝ)) : ℂ)) (Ioi 0) := h13.add h5
  rw [hpt, integral_sub h135 hRi, integral_add h13 h5,
    integral_sub h1 h3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]
  simp only [hE]
  rw [planck_moment_one, planck_moment_two, planck_moment_three]
  generalize (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 7 / (z ^ 6 * ((t : ℂ) ^ 2 + z ^ 2) *
    ((Real.exp (2 * Real.pi * t) : ℂ) - 1))) = R at hR ⊢
  rw [← norm_neg]
  convert hR using 2
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring_nf

end LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6
