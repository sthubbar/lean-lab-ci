import LeanLab.HelfgottMajor.BookZeroHonest1123
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_short_conductor_le_height

/-!
# S16BmorFromThm11: Corollary 1.2 of Bennett, Martin, O'Bryant, Rechnitzer from their Theorem 1.1

FABLE RESET BURST fable-20261129, session S16, step bmor-from-thm11.

Source: Bennett, Martin, O'Bryant and Rechnitzer, Counting zeros of Dirichlet L-functions, Math.
Comp. 90 2021, pages 1455 to 1482, Theorem 1.1 and Corollary 1.2, journal page 1456.
WAITING COPY: the paper is not in papers/; both statements are taken from the two existing LEAFs
of this folder, which cite the page.

The folder carries the two sided zero count of that paper as two separate cited LEAFs:
* `ZeroCount1623.bennett_two_sided_zero_count`, Theorem 1.1: with `ℓ = log (q (T + 2) / (2π))`,
  `N(T, χ) = 0` if `ℓ ≤ 1.567`, and otherwise
  `|N(T, χ) - (T/π log (qT/(2πe)) - χ(-1)/4)| ≤ 0.22737 ℓ + 2 log (1 + ℓ) - 0.5`;
* `BookZeroHonest1123.bmor_two_sided`, Corollary 1.2, the member
  `|N(T, χ) - T/π log (qT/(2πe))| ≤ 0.298 log (qT) + 4.358` of the printed minimum.
In the paper the corollary is a consequence of the theorem. That step is PROVED here as
`bmor_two_sided_of_thm11`, the statement of the LEAF `bmor_two_sided` with an rfl type check,
CONDITIONAL ON `bennett_two_sided_zero_count` only. So one of the two walls is enough.

The arithmetic, for `q ≥ 2` and `T ≥ 5/7`:
* `T + 2 ≤ 3.8 T`, so `ℓ ≤ log (qT) - log (2π/3.8) ≤ log (qT) - 0.50286`;
* `log (1 + ℓ) ≤ (1 + ℓ)/28.32 - 1 + log 28.32`, the tangent of the logarithm at `28.32`, and
  `log 28.32 ≤ 3.34361`;
* together `0.22737 ℓ + 2 log (1 + ℓ) - 1/4 ≤ 0.2979915 log (qT) + 4.357994`.
The constant `4.358` of the corollary is tight: mpmath gives the least slack `0.00033`, at
`T = 5/7` and `q` near `1.69 * 10^12`; the proof keeps `0.000006` of it.
* For `ℓ ≤ 1.567` the count is `0` and the main term lies between `-1` and `4.2`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16BmorFromThm11
open LeanLab.HelfgottMajor.ZeroCount1623

/-- `e^0.50286 ≤ 1.653444`, from the Taylor polynomial of degree 8 with remainder. -/
theorem exp_c_le : Real.exp 0.50286 ≤ 1.653444 := by
  have h := Real.exp_bound' (x := 0.50286) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `28.32 ≤ e^3.34361`, from `e > 2.7182818283` and the Taylor polynomial of degree 7. -/
theorem le_exp_lx : (28.32 : ℝ) ≤ Real.exp 3.34361 := by
  have hsplit : Real.exp 3.34361 = Real.exp 1 ^ 3 * Real.exp 0.34361 := by
    rw [show (3.34361 : ℝ) = ((3 : ℕ) : ℝ) * 1 + 0.34361 by norm_num, Real.exp_add,
      Real.exp_nat_mul]
  have hs := Real.sum_le_exp_of_nonneg (x := 0.34361) (by norm_num) 8
  have he := Real.exp_one_gt_d9
  have he3 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) he.le 3
  have hs' : (1.41002 : ℝ) ≤ Real.exp 0.34361 := by
    refine le_trans ?_ hs
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsplit]
  calc (28.32 : ℝ) ≤ 2.7182818283 ^ 3 * 1.41002 := by norm_num
    _ ≤ Real.exp 1 ^ 3 * Real.exp 0.34361 :=
        mul_le_mul he3 hs' (by norm_num) (by positivity)

/-- `log (3.8/(2π)) ≤ -0.50286`. -/
theorem log_38_le : Real.log (3.8 / (2 * Real.pi)) ≤ -0.50286 := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d6
  have hc := exp_c_le
  have hcpos := Real.exp_pos (0.50286 : ℝ)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg,
    le_inv_comm₀ (by positivity) hcpos, inv_div, le_div_iff₀ (by norm_num)]
  linarith

/-- `log 28.32 ≤ 3.34361`. -/
theorem log_2832_le : Real.log 28.32 ≤ 3.34361 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact le_exp_lx

/-- PROVED CONDITIONAL ON `ZeroCount1623.bennett_two_sided_zero_count` only: the statement of
the LEAF `BookZeroHonest1123.bmor_two_sided`, Bennett, Martin, O'Bryant, Rechnitzer, Math. Comp.
90 2021, Corollary 1.2, journal page 1456, the member `0.298 log qT + 4.358`, deduced from
Theorem 1.1 of the same paper as the paper does. -/
theorem bmor_two_sided_of_thm11 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T) :
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
      T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
        0.298 * Real.log ((q : ℝ) * T) + 4.358 := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT0 : 0 < T := by linarith
  have hqT : (10 / 7 : ℝ) ≤ q * T := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 2) (by linarith : (0 : ℝ) ≤ T - 5 / 7)]
  have hqT0 : 0 < (q : ℝ) * T := by linarith
  have hL0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by linarith)
  have hB := bennett_two_sided_zero_count χ hχ hq hT
  have hmainlog : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) =
      Real.log ((q : ℝ) * T) - Real.log (2 * Real.pi) - 1 := by
    rw [Real.log_div hqT0.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hℓ : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) =
      Real.log ((q : ℝ) * (T + 2)) - Real.log (2 * Real.pi) :=
    Real.log_div (by positivity) (by positivity)
  have hmono : Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_le_log hqT0 (by nlinarith)
  have hP : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero hpi.ne'
  have hre : |(χ (-1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm (χ (-1))).trans (DirichletCharacter.norm_le_one χ (-1))
  rw [hmainlog] at hB ⊢
  by_cases hcase : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) ≤ 1.567
  · have hN0 := hB.1 hcase
    rw [hN0, zero_sub, abs_neg]
    have hexp : (q : ℝ) * (T + 2) / (2 * Real.pi) ≤ Real.exp 1.567 :=
      (Real.log_le_iff_le_exp (by positivity)).mp hcase
    have he2 : Real.exp 1.567 ≤ 7.3891 := by
      have h1 : Real.exp 1.567 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h3 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
      rw [h2] at h1
      exact h1.trans (h3.trans (by norm_num))
    have hTpi : T / Real.pi ≤ 7.3891 := by
      rw [div_le_iff₀ hpi]
      rw [div_le_iff₀ (by positivity)] at hexp
      have hprod : 0 ≤ ((q : ℝ) - 2) * (T + 2) := mul_nonneg (by linarith) (by linarith)
      have h5 : Real.exp 1.567 * (2 * Real.pi) ≤ 7.3891 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right he2 (by positivity)
      nlinarith
    have hTpi0 : 0 ≤ T / Real.pi := by positivity
    have hup : Real.log ((q : ℝ) * T) - Real.log (2 * Real.pi) - 1 ≤ 0.567 := by
      rw [hℓ] at hcase
      linarith
    have h1 : T / Real.pi * (Real.log ((q : ℝ) * T) - Real.log (2 * Real.pi) - 1) ≤
        T / Real.pi * 0.567 := mul_le_mul_of_nonneg_left hup hTpi0
    have hlogpi : Real.log (Real.pi / T) ≤ Real.pi / T - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hpi.ne' hT0.ne'] at hlogpi
    have h2T : Real.log (2 * T) ≤ Real.log ((q : ℝ) * T) :=
      Real.log_le_log (by positivity)
        (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 2) hT0.le])
    rw [Real.log_mul two_ne_zero hT0.ne'] at h2T
    have hlow : Real.log (2 * Real.pi) + 1 - Real.log ((q : ℝ) * T) ≤ Real.pi / T := by
      rw [hP]
      linarith
    have h3 : T / Real.pi * (Real.log (2 * Real.pi) + 1 - Real.log ((q : ℝ) * T)) ≤
        T / Real.pi * (Real.pi / T) := mul_le_mul_of_nonneg_left hlow hTpi0
    have h4 : T / Real.pi * (Real.pi / T) = 1 := by
      field_simp
    rw [abs_le]
    constructor
    · linarith
    · linarith
  · have hgt : 1.567 < Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) := not_le.mp hcase
    have hB2 := abs_le.mp (hB.2 hgt)
    have hre' := abs_le.mp hre
    have h38 : (q : ℝ) * (T + 2) / (2 * Real.pi) ≤ (q : ℝ) * T * (3.8 / (2 * Real.pi)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ)) (by linarith : (0 : ℝ) ≤ 2.8 * T - 2)])
        (by positivity)
    have hℓL : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) ≤
        Real.log ((q : ℝ) * T) - 0.50286 := by
      have h := Real.log_le_log (by positivity) h38
      rw [Real.log_mul hqT0.ne' (by positivity)] at h
      have h' := log_38_le
      linarith
    have hpos1 : 0 < 1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) := by linarith
    have hlog1 := Real.log_le_sub_one_of_pos
      (show 0 < (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) / 28.32 by positivity)
    rw [Real.log_div hpos1.ne' (by norm_num)] at hlog1
    have hx0 := log_2832_le
    have e2 : (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) / 28.32 =
        (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) * (100 / 2832) := by ring
    rw [e2] at hlog1
    have e1 : Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) ≤
        (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) * (100 / 2832) - 1 + 3.34361 := by
      linarith
    have hB21 := hB2.1
    have hB22 := hB2.2
    have hr1 := hre'.1
    have hr2 := hre'.2
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

example : type_of% @bmor_two_sided_of_thm11 =
    type_of% @LeanLab.HelfgottMajor.BookZeroHonest1123.bmor_two_sided := rfl

end LeanLab.HelfgottMajor.S16BmorFromThm11

#print axioms LeanLab.HelfgottMajor.S16BmorFromThm11.exp_c_le
#print axioms LeanLab.HelfgottMajor.S16BmorFromThm11.le_exp_lx
#print axioms LeanLab.HelfgottMajor.S16BmorFromThm11.log_38_le
#print axioms LeanLab.HelfgottMajor.S16BmorFromThm11.log_2832_le
#print axioms LeanLab.HelfgottMajor.S16BmorFromThm11.bmor_two_sided_of_thm11
