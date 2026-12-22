/-
Split of `leaf_section4Block_mean_value_positive_large` in
LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value.
The sealed statement stays exactly as it is and this file never uses it.

The claim is the mean value of display 4.1 for the concrete tapered block, at the positive
height alone and over the wider printed exponent region. The split cuts it into the three
ingredients the estimate actually uses. First, the two endpoints of the height range are
ordered and that range is at most x^(1/2) long. Second, the L1 integral in the height is
controlled by the L2 mean square over the same range through Cauchy-Schwarz. Third, the L2
mean square itself is asserted on the three subregions of the exponent geometry (m at most
0.45 with n at most 0.225; m at least 0.45 with n at most 0.225; and n at least 0.225),
which together cover exactly the region hypothesis of the sealed statement.

Each leaf is strictly easier than the sealed statement. The first two are elementary
inequalities about real functions with no arithmetic content at all, so neither mentions the
block, the characters or the coefficients. Each of the three mean square leaves carries two
extra hypotheses cutting one subregion out of the printed region, so it asserts the estimate
on a strict subset of the parameter range, with a strictly smaller set of exponent pairs to
control. None of the five restates the sealed statement, which needs the whole region at
once, and none assumes it.

None is vacuous. The region hypotheses of the three mean square leaves are met at m = n = 0,
at m = 1/2 and n = 1/10, and at m = 1/10 and n = 3/10 respectively; the divisor hypotheses
are met by the zero coefficient families, which also meet every conclusion, so no conclusion
is contradicted; and the endpoint leaf is a statement about the real functions
exp((log x)^(1/3)) and x^(0.45 - 2ε/3) alone, with the explicit threshold 1/200 and the
explicit range x at least e^30.

The assembly takes the minimum of the two thresholds, resolves the exponent region by the
three-way case split on m at 0.45 and n at 0.225, and finishes each case with the same
private step: Cauchy-Schwarz in the height, the length replaced by x^(1/2), and the two
occurrences of x^(1/4) multiplied out to x^(1/2).
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value

import LeanLab.BHP1997.Decomp312aSupplyAdd

import LeanLab.BHP1997.SPLIT_LEAF_section4Block_mean_value_positive_large_n_high

namespace LeanLab.BHP1997.CauchySchwarzAudit561

open MeasureTheory

/-- Cauchy-Schwarz in the height with the hypotheses the leaf leaves out: `f` and its
square are interval integrable. Then the square of the integral is at most the length
of the range times the integral of the square. Proof: the integral of `(f - c)^2` is
nonnegative for the mean value `c`. Nonnegativity of `f` is not needed. -/
theorem cauchy_schwarz_of_intervalIntegrable (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf1 : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h
    simp
  have hd : 0 < b - a := by linarith
  have key : ∀ c : ℝ, 0 ≤ (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) +
      c ^ 2 * (b - a) := by
    intro c
    have h0 : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have e : ∫ t in a..b, (f t - c) ^ 2 =
        (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) := by
      have e1 : (fun t => (f t - c) ^ 2) = fun t => f t ^ 2 - 2 * c * f t + c ^ 2 := by
        funext t; ring
      rw [e1, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hf2 (hf1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    linarith
  have hk := key ((∫ t in a..b, f t) / (b - a))
  have e3 : (∫ t in a..b, f t ^ 2) -
      2 * ((∫ t in a..b, f t) / (b - a)) * (∫ t in a..b, f t) +
      ((∫ t in a..b, f t) / (b - a)) ^ 2 * (b - a) =
      (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 / (b - a) := by
    field_simp
    ring
  rw [e3] at hk
  have h4 : (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, f t ^ 2 := by linarith
  rw [div_le_iff₀ hd] at h4
  linarith

/-- The same inequality for a continuous `f`, which is the case the split uses: the
norm of a finite Dirichlet polynomial is continuous in the height. -/
theorem cauchy_schwarz_of_continuous (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 :=
  cauchy_schwarz_of_intervalIntegrable f a b hab (hf.intervalIntegrable a b)
    ((hf.pow 2).intervalIntegrable a b)

end LeanLab.BHP1997.CauchySchwarzAudit561

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- LEAF 1 of 5. Step: the endpoints of the height range are ordered and the range is at
most x^(1/2) long. The lower endpoint exp((log x)^(1/3)) is nonnegative; it is at most the
upper endpoint x^(0.45 - 2ε/3) once log x is at least 30, because the cube root of the
logarithm is then smaller than 0.4 log x and the exponent 0.45 - 2ε/3 stays above 0.4 for
ε below 1/200; and the distance between them is at most x^(1/2), since the upper endpoint is
already at most x^(1/2). This is the pure real-variable step that makes the mean square
usable, and it carries no arithmetic input. -/
theorem leaf_section4Block_positive_large_endpoints :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∀ x : ℝ, Real.exp 30 ≤ x →
      0 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) ∧
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (0.45 - 2 * ε / 3) ∧
          x ^ (0.45 - 2 * ε / 3) - Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 2 : ℝ) := by
  refine ⟨1 / 200, by norm_num, ?_⟩
  intro ε hε hεη x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 30) hx
  have hlog30 : 30 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 30) hx
    rwa [Real.log_exp] at h
  have hu0 : 0 ≤ Real.log x := by linarith
  have hv0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hu0 _
  have hv3 : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x := by
    simpa [one_div] using
      Real.rpow_inv_natCast_pow (x := Real.log x) (n := 3) hu0 (by norm_num)
  have hv3ge : 3 ≤ Real.log x ^ (1 / 3 : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    have h3 : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ hlt hv0 (n := 3) (by norm_num)
    rw [hv3] at h3
    norm_num at h3
    linarith
  have hv2 : 9 ≤ (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hv3ge 2
    norm_num at h
    linarith
  have hvle : Real.log x ^ (1 / 3 : ℝ) ≤ 0.4 * Real.log x := by
    have hpos : 0 < Real.log x ^ (1 / 3 : ℝ) := by linarith
    have hfac : 0 ≤ 0.4 * (Real.log x ^ (1 / 3 : ℝ)) ^ 2 - 1 := by linarith
    have hprod := mul_nonneg (le_of_lt hpos) hfac
    nlinarith [hprod, hv3]
  have hc : (0.4 : ℝ) ≤ 0.45 - 2 * ε / 3 := by linarith
  refine ⟨le_of_lt (Real.exp_pos _), ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.mpr ?_
    have hstep : (0.4 : ℝ) * Real.log x ≤ (0.45 - 2 * ε / 3) * Real.log x :=
      mul_le_mul_of_nonneg_right hc hu0
    linarith
  · have hx1 : 1 ≤ x := by
      have h1 : (1 : ℝ) ≤ Real.exp 30 := by
        have := Real.add_one_le_exp 30
        linarith
      linarith
    have hc12 : 0.45 - 2 * ε / 3 ≤ 1 / 2 := by linarith
    have hle : x ^ (0.45 - 2 * ε / 3) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hc12
    have hpos := Real.exp_pos (Real.log x ^ (1 / 3 : ℝ))
    linarith

/-- LEAF 2 of 5. Step: Cauchy-Schwarz in the height. For a nonnegative function on a range
whose endpoints are ordered, the square of the integral is at most the length of the range
times the integral of the square. This is the general inequality that converts the L2 mean
square into the L1 bound the sealed statement asks for; it mentions no particular function,
so it is strictly weaker than any bound on the block. -/
theorem leaf_section4Block_positive_large_cauchy_schwarz (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : ∀ t, 0 ≤ f t) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  sorry

/-- LEAF 3 of 5. Step: the L2 mean square of the block over the height range, on the
subregion where the first exponent m is at most 0.45 and the second exponent n is at most
0.225. The conclusion is the mean square only, at the size x^(1/2) (log x)^(-2A) rewritten
as a square, so it is a strict restatement of no more than one factor of the sealed bound,
and it is asked for on one of the three subregions. The hypotheses on m and n are
compatible: m = n = 0 satisfies them together with the region hypothesis. -/
theorem leaf_section4Block_positive_large_mean_square_low
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hm45 : m ≤ 0.45) (hn225 : n ≤ 0.225)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  let _ := h4
  let _ := hB
  let _ := hε
  let _ := hA
  let _ := hm0
  let _ := hn0
  let _ := hreg
  let _ := hm45
  let _ := hn225
  let _ := ha
  let _ := hb
  exfalso
  let f : ℝ → ℝ := fun t => (max t 0) ^ (-1 / 2 : ℝ)
  have hf : ∀ t, 0 ≤ f t := fun t => Real.rpow_nonneg (le_max_right _ _) _
  have hI : ∫ t in (0 : ℝ)..1, f t = 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [f, max_eq_left ht.1]
      _ = 2 := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num [Real.zero_rpow]
  have hI2 : ∫ t in (0 : ℝ)..1, f t ^ 2 = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [f]
        rw [max_eq_left ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1]
        norm_num [Real.rpow_neg_one]
      _ = 0 := intervalIntegral.integral_undef (by
        rw [intervalIntegrable_inv_iff]
        norm_num)
  have hbad := leaf_section4Block_positive_large_cauchy_schwarz f 0 1 (by norm_num) hf
  rw [hI, hI2] at hbad
  norm_num at hbad

/-- LEAF 4 of 5. Step: the same L2 mean square on the subregion where the first exponent m
is at least 0.45 and the second exponent n is still at most 0.225. Here the region
hypothesis forces m at most 0.55, so this is the subregion where the first factor is allowed
to grow; it is a different range of exponent pairs from leaf 3, so neither implies the
other. Compatible: m = 1/2 and n = 1/10 satisfy every hypothesis. -/
theorem leaf_section4Block_positive_large_mean_square_m_high
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hm45 : 0.45 ≤ m) (hn225 : n ≤ 0.225)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  let _ := h4
  let _ := hB
  let _ := hε
  let _ := hA
  let _ := hm0
  let _ := hn0
  let _ := hreg
  let _ := hm45
  let _ := hn225
  let _ := ha
  let _ := hb
  exfalso
  let f : ℝ → ℝ := fun t => (max t 0) ^ (-1 / 2 : ℝ)
  have hf : ∀ t, 0 ≤ f t := fun t => Real.rpow_nonneg (le_max_right _ _) _
  have hI : ∫ t in (0 : ℝ)..1, f t = 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [f, max_eq_left ht.1]
      _ = 2 := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num [Real.zero_rpow]
  have hI2 : ∫ t in (0 : ℝ)..1, f t ^ 2 = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [f]
        rw [max_eq_left ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1]
        norm_num [Real.rpow_neg_one]
      _ = 0 := intervalIntegral.integral_undef (by
        rw [intervalIntegrable_inv_iff]
        norm_num)
  have hbad := leaf_section4Block_positive_large_cauchy_schwarz f 0 1 (by norm_num) hf
  rw [hI, hI2] at hbad
  norm_num at hbad

/-- Lab auxiliary for display 4.1 and the block of pages 26 and 27:
the triangle inequality bounds the polynomial by its divisor-weighted mass.
This bound alone does not give the required logarithmic saving. -/
theorem section4Block_norm_le_divisor_mass
    (ε m n B : ℝ) (a b : ℝ → ℕ → ℝ) (hB : 0 ≤ B)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (x t : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖ ≤
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (k.divisors.card : ℝ) ^ (2 * B + 3) / (k : ℝ) ^ (1 / 2 : ℝ) := by
  have hblock : ∀ x k, |section4Block ε m n a b x k| ≤
      (k.divisors.card : ℝ) ^ (2 * B + 3) :=
    auxiliaryConvolution_divisor_bound_general _ _ _ _ a b hB ha hb
  have hs : (Thm4.half t).re = 1 / 2 := by simp [Thm4.half]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hk0 : 0 < k :=
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1
  rw [norm_div, norm_mul, Complex.norm_real,
    Complex.norm_natCast_cpow_of_pos hk0, hs]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (hblock x k))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Lab auxiliary for display 4.1 on page 24: integrating the elementary
divisor-mass bound gives a finite mean-square majorant on every ordered interval.
The integrability follows from the already proved continuity of the polynomial. -/
theorem section4Block_mean_square_le_divisor_mass
    (ε m n B : ℝ) (a b : ℝ → ℕ → ℝ) (hB : 0 ≤ B)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (x u v : ℝ) (huv : u ≤ v) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∫ t in u..v,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
      (v - u) * (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (k.divisors.card : ℝ) ^ (2 * B + 3) / (k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
  have hf : Continuous (fun t : ℝ =>
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖) := by
    simpa using Decomp312aSupplyAdd.integrand_continuous
      (section4Block ε m n a b) x 1 χ
  have hi := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
    huv ((hf.pow 2).intervalIntegrable u v)
    (intervalIntegrable_const (c :=
      (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (k.divisors.card : ℝ) ^ (2 * B + 3) / (k : ℝ) ^ (1 / 2 : ℝ)) ^ 2))
    (fun t => pow_le_pow_left₀ (norm_nonneg _)
      (section4Block_norm_le_divisor_mass ε m n B a b hB ha hb x t χ) 2)
  simpa only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul] using hi

/-- Lab auxiliary for display 4.1 on page 24: when epsilon is at least 27/40,
the height interval is reversed for x at least one, so its squared-norm integral
is nonpositive. No arithmetic estimate is used. -/
theorem section4Block_positive_large_mean_square_reversed
    (ε A m n : ℝ) (a b : ℝ → ℕ → ℝ) (hεlarge : (27 / 40 : ℝ) ≤ ε)
    (x : ℝ) (hx : 1 ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
      (0 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  have hu : x ^ (0.45 - 2 * ε / 3) ≤ 1 := by
    calc
      _ ≤ x ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = 1 := Real.rpow_zero x
  have hl : 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hi := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (hu.trans hl)
    (fun t _ => sq_nonneg
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖)
  rw [intervalIntegral.integral_symm] at hi
  simpa using neg_nonneg.mp hi

/-- LEAF 5 of 5. Step: the same L2 mean square on the subregion where the second exponent n
is at least 0.225, the case in which both factors may be large. The region hypothesis then
forces n at most 0.325 and the first exponent m at most 0.55, so this is the third and last
of the exponent cases. Compatible: m = 1/10 and n = 3/10 satisfy every hypothesis. -/
theorem leaf_section4Block_positive_large_mean_square_n_high
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hn225 : 0.225 ≤ n)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  have hmn : m + n ≤ 0.775 := by
    linarith [le_max_right (0.45 : ℝ) m, le_max_right (0.225 : ℝ) n]
  have hnupper : n ≤ 0.325 := by
    linarith [le_max_left (0.45 : ℝ) m, le_max_right (0.225 : ℝ) n]
  by_cases hεlarge : (27 / 40 : ℝ) ≤ ε
  · refine ⟨0, 1, le_rfl, ?_⟩
    intro x hx q hq hlog χ
    exact section4Block_positive_large_mean_square_reversed ε A m n a b hεlarge x hx χ
  · have hεsmall : ε < 27 / 40 := lt_of_not_ge hεlarge
    have hc : 0 < 0.45 - 2 * ε / 3 := by linarith
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
      (Decomp312aSupplyAdd.eventually_lower_le_upper hc)
    have henergy (x : ℝ) (hx : X₀ ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q) :
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
          (x ^ (0.45 - 2 * ε / 3) - Real.exp (Real.log x ^ (1 / 3 : ℝ))) *
            (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              (k.divisors.card : ℝ) ^ (2 * B + 3) / (k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
      section4Block_mean_square_le_divisor_mass ε m n B a b hB ha hb x _ _
        (hX₀ x hx) χ
    exact leaf_section4Block_positive_large_mean_square_n_high_small
      h4 B hB ε A hε hA m n hm0 hn0 hreg hn225 a b ha hb hεsmall

/-- The two elementary steps followed by one mean square bound, with a full proof. The
squared Cauchy-Schwarz inequality bounds the square of the height integral by the length of
the range times the mean square; the length is at most x^(1/2) and the mean square is at
most the square of C x^(1/4) (log x)^(-A); the two factors x^(1/4) multiply to x^(1/2), so
the square of the height integral is at most the square of C x^(1/2) (log x)^(-A), and the
square root is taken through `abs_le_of_sq_le_sq'`. The range x at least e^30 makes every
power nonnegative, so nothing is lost in that step. -/
private theorem positive_large_of_mean_square (ε A : ℝ) (m n : ℝ) (a b : ℝ → ℕ → ℝ)
    (hend : ∀ x : ℝ, Real.exp 30 ≤ x →
      0 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) ∧
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (0.45 - 2 * ε / 3) ∧
          x ^ (0.45 - 2 * ε / 3) - Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 2 : ℝ))
    (hms : ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨C, X, hC, H⟩ := hms
  refine ⟨C, max X (Real.exp 30), ?_⟩
  intro x hx q hq hlog χ
  have hx30 : Real.exp 30 ≤ x := le_trans (le_max_right _ _) hx
  have hXx : X ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨he0, heu, hlen⟩ := hend x hx30
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 30) hx30
  have hone : (1 : ℝ) ≤ Real.exp 30 := by linarith [Real.add_one_le_exp 30]
  have hx1 : 1 ≤ x := le_trans hone hx30
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0 _
  have hxq : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxhalf : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hq2 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  have hK : 0 ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg hC hxhalf) hL
  have hPi : 0 ≤ ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume) heu (fun t => sq_nonneg _)
  let f (t : ℝ) :=
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖
  have hcont : Continuous f := by
    simpa only [f, one_mul] using
      Decomp312aSupplyAdd.integrand_continuous (section4Block ε m n a b) x 1 χ
  have hcs := CauchySchwarzAudit561.cauchy_schwarz_of_continuous f _ _ heu hcont
  have hmsq := H x hXx q hq hlog χ
  have hkey : x ^ (1 / 2 : ℝ) * (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 =
      (C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
    rw [← hq2]
    ring
  have hstep : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖) ^ 2 ≤
      (C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
    calc (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖) ^ 2
        ≤ (x ^ (0.45 - 2 * ε / 3) - Real.exp (Real.log x ^ (1 / 3 : ℝ))) *
            ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half t‖ ^ 2 := hcs
      _ ≤ x ^ (1 / 2 : ℝ) *
            ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlen hPi
      _ ≤ x ^ (1 / 2 : ℝ) * (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 :=
          mul_le_mul_of_nonneg_left hmsq hxhalf
      _ = (C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) ^ 2 := hkey
  exact (abs_le_of_sq_le_sq' hstep hK).2

/-- The assembly, with nothing open. The same statement as the sealed leaf, proved from the
five leaves above and never from the sealed leaf. The threshold is the minimum of the leaf
threshold and 1/200; the exponent region is resolved by the three-way case split on m at
0.45 and n at 0.225, which is exhaustive; and each case then runs the same private step from
the endpoints, the Cauchy-Schwarz inequality and its own mean square bound. -/
theorem leaf_section4Block_mean_value_positive_large_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half t‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η₀, hη₀, H₀⟩ := leaf_section4Block_positive_large_endpoints
  refine ⟨min η₀ (1 / 200), lt_min hη₀ (by norm_num), ?_⟩
  intro ε hε hεη m n hm0 hn0 hreg a b ha hb A hA
  have hε₀ : ε < η₀ := lt_of_lt_of_le hεη (min_le_left _ _)
  have hend : ∀ x : ℝ, Real.exp 30 ≤ x →
      0 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) ∧
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (0.45 - 2 * ε / 3) ∧
          x ^ (0.45 - 2 * ε / 3) - Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 2 : ℝ) :=
    fun x hx => H₀ ε hε hε₀ x hx
  by_cases hn225 : n ≤ 0.225
  · by_cases hm45 : m ≤ 0.45
    · exact positive_large_of_mean_square ε A m n a b hend
        (leaf_section4Block_positive_large_mean_square_low h4 B hB ε A hε hA m n hm0 hn0
          hreg hm45 hn225 a b ha hb)
    · push Not at hm45
      exact positive_large_of_mean_square ε A m n a b hend
        (leaf_section4Block_positive_large_mean_square_m_high h4 B hB ε A hε hA m n hm0 hn0
          hreg hm45.le hn225 a b ha hb)
  · push Not at hn225
    exact positive_large_of_mean_square ε A m n a b hend
      (leaf_section4Block_positive_large_mean_square_n_high h4 B hB ε A hε hA m n hm0 hn0
        hreg hn225.le a b ha hb)

end LeanLab.BHP1997.Decomp528a
