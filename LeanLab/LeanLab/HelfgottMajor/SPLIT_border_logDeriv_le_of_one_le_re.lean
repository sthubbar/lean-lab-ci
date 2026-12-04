import LeanLab.HelfgottMajor.SPLIT_strip_count_at_one_le_explicit
import LeanLab.HelfgottMajor.SPLIT_vonMangoldt_tsum_eleven_tenths_le
import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-!
# Split of `border_logDeriv_le_of_one_le_re` (`HelfgottMajor/SPLIT_border_norm_logDeriv_le`)

The target bounds `‖g'/g‖` by `0.5 log q + 11.7` on the part of the border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` with `1 ≤ Re u`, where `g` is `L(s, χ)` for a nontrivial primitive
`χ` and the pole removed `(s - 1) ζ(s)` for the trivial one.  That part of the border is the
right side `Re u = 5/4` together with the two short pieces `1 ≤ Re u ≤ 5/4`, `Im u = ±3/2`.

The cut separates the three mechanisms at work:

* the trivial character, where primitivity forces `q = 1` and `g` is `(s - 1) ζ(s)`; this is a
  fixed function and the bound is a numerical fact about `ζ` at small height, leaf
  `border_principal_logDeriv_le_of_one_le_re`;
* the region `11/10 ≤ Re u` for a nontrivial character, where `L'/L` is the absolutely
  convergent twisted von Mangoldt series, so `‖L'/L(u)‖ ≤ -ζ'/ζ(Re u)`.  This comparison is
  proved below as `norm_logDeriv_LFunction_le_vonMangoldt_tsum`, from Mathlib's
  `LSeries_twist_vonMangoldt_eq`; the series decreases in `Re u`, proved, and what remains is the
  numerical value `-ζ'/ζ(11/10) = 9.441...`, leaf `vonMangoldt_tsum_eleven_tenths_le`;
* the short pieces `1 ≤ Re u ≤ 11/10`, `Im u = ±3/2`, for a nontrivial character, where the
  series does not converge absolutely.  Note the doc comment of the parent leaf claims absolute
  convergence on all of `1 ≤ Re u`; that is wrong at `Re u = 1`, and this piece needs an
  explicit zero free region, leaf `border_nonprincipal_logDeriv_le_near_one`.

The assembly `border_logDeriv_le_of_one_le_re_split` proves the parent leaf statement from the
three leaves and the proved comparison, with nothing else.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitStripCount

open Real MeasureTheory Set Filter
open scoped Topology LSeries.notation
open LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- On `1 < Re s` the logarithmic derivative of `L(s, χ)` is minus the `L`-series of the twist
`χ Λ`, Davenport, Multiplicative Number Theory, chapter 12, and so its norm is at most the
series `∑ Λ(n) n^{-Re s} = -ζ'/ζ(Re s)`, since `‖χ(n)‖ ≤ 1`.  Proved from Mathlib's
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`; no hypothesis on `χ`. -/
theorem norm_logDeriv_LFunction_le_vonMangoldt_tsum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ s.re := by
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries (fun n => χ n) := by
    filter_upwards [hU] with z hz using DirichletCharacter.LFunction_eq_LSeries χ hz
  have hlog : logDeriv (DirichletCharacter.LFunction χ) s =
      -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s := by
    rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div, neg_neg]
  rw [hlog, norm_neg]
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hΛ : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)
  have hR : (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ s.re) =
      fun n => ‖LSeries.term ↗ArithmeticFunction.vonMangoldt (s.re : ℂ) n‖ := by
    funext n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [if_neg hn, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg
        ArithmeticFunction.vonMangoldt_nonneg]
  rw [hR]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum.norm hΛ.norm
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, if_neg hn, Complex.ofReal_re]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

/-- LEAF: the value of `-ζ'/ζ` at `11/10`, a numerical fact, classical, see Davenport chapter 12
for `-ζ'/ζ(σ) = ∑ Λ(n) n^{-σ}` on `σ > 1`; its value at `11/10` is `9.4410...` by mpmath.
MEDIUM: an explicit Chebyshev bound `ψ(x) ≤ 1.04 x`, Rosser and Schoenfeld 1962, by partial
summation gives `∑ Λ(n) n^{-σ} ≤ 1.04 σ / (σ - 1) = 11.44` at `σ = 11/10`. -/
theorem vonMangoldt_tsum_eleven_tenths_le :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (11 / 10 : ℝ) ≤ 11.7 := by
  exact LeanLab.HelfgottMajor.SplitVonMangoldtTsum.vonMangoldt_tsum_eleven_tenths_le_split

/-- The real series `∑ Λ(n) n^{-σ}` converges on `σ > 1`, from Mathlib's
`ArithmeticFunction.LSeriesSummable_vonMangoldt`. -/
theorem vonMangoldt_real_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ) := by
  have hΛ : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  refine hΛ.norm.congr (fun n => ?_)
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg]

/-- The series `∑ Λ(n) n^{-σ} = -ζ'/ζ(σ)` decreases in `σ`, so on `11/10 ≤ σ` it is at most its
value at `11/10`, which the leaf `vonMangoldt_tsum_eleven_tenths_le` bounds by `11.7`. -/
theorem vonMangoldt_tsum_le_of_eleven_tenths_le (σ : ℝ) (hσ : 11 / 10 ≤ σ) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ ≤ 11.7 := by
  refine le_trans ?_ vonMangoldt_tsum_eleven_tenths_le
  refine Summable.tsum_le_tsum (fun n => ?_) (vonMangoldt_real_summable (by linarith))
    (vonMangoldt_real_summable (by norm_num))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hσ

end LeanLab.HelfgottMajor.SplitStripCount

/-! ### Inlined numerical development for the principal leaf `border_principal_logDeriv_le_of_one_le_re`

Transplanted verbatim from the two modules on main that prove it and that **import this file**,
so they cannot be imported here: `HelfgottMajor/SPLIT_border_principal_logDeriv_le_near_one.lean`
(namespace `SplitPrincipalNearOne`, 5931 lines, fully proved) and
`HelfgottMajor/SPLIT_border_principal_logDeriv_le_of_one_le_re.lean` (namespace
`SplitPrincipalBorder`).  The only edits are the replacement of that module's unfinished leaf by the
delegation below, the renaming of the two namespaces to `SplitPrincipalNearOneInlinedFile` and
`SplitPrincipalBorderInlinedFile` so that the declarations do not collide with the same names in
those two modules (which import this file), and this note.  Each declaration's statement is
unchanged.  AI wrote this Lean code.  Binary Goldbach is OPEN. -/

namespace LeanLab.HelfgottMajor.SplitPrincipalNearOneInlinedFile

open Real Complex
open LeanLab.HelfgottArcs Decomp269a Decomp269b
open MeasureTheory

/-! ## A numerical toolkit

The private lemmas below `Euler–Maclaurin at N = 10` are copied from
`HelfgottMajor/SPLIT_norm_main_part_ge` (already proved there): `exp`/`cos`/`sin` Taylor bounds,
bounds on `log n` and on `n^{-σ}` for the grid `σ = 1 + k/20`, `k ≤ 4`, `y = ±3/2`, and the
ten term main part bounds `norm_main_part_grid_ge`. -/

/-- `exp` Taylor bound to order twelve on `|x| ≤ 1`, with a `10⁻⁸` remainder. -/
private lemma exp12 (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040
      + x^8/40320 + x^9/362880 + x^10/3628800 + x^11/39916800)| ≤ 1/100000000 := by
  have h := Real.exp_bound (x := x) hx (n := 12) (by norm_num)
  have he : (∑ m ∈ Finset.range 12, x ^ m / m.factorial) = 1 + x + x^2/2 + x^3/6 + x^4/24
      + x^5/120 + x^6/720 + x^7/5040 + x^8/40320 + x^9/362880 + x^10/3628800
      + x^11/39916800 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [he] at h
  refine h.trans ?_
  have hx1 : |x| ^ 12 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hC0 : (0:ℝ) ≤ (Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) := by positivity
  have hC : (Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) ≤ 1/100000000 := by
    norm_num [Nat.factorial]
  nlinarith [abs_nonneg x]

/-- `exp` Taylor bound to order nineteen on `|x| ≤ 3`, with a `10⁻⁸` remainder. -/
private lemma exp_big (x : ℝ) (hx : |x| ≤ 3) :
    |Real.exp x - (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320
      + x^9/362880 + x^10/3628800 + x^11/39916800 + x^12/479001600 + x^13/6227020800
      + x^14/87178291200 + x^15/1307674368000 + x^16/20922789888000 + x^17/355687428096000
      + x^18/6402373705728000 + x^19/121645100408832000)| ≤ 1/100000000 := by
  have h := Complex.exp_bound' (x := (x:ℂ)) (n := 20) (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    linarith [abs_nonneg x, hx])
  have hterm : ∀ m : ℕ, ((x:ℂ)^m/(m.factorial:ℂ)).re = x^m/(m.factorial:ℝ) := by
    intro m
    have h1 : ((x:ℂ)^m) = ((x^m : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((m.factorial : ℂ)) = ((m.factorial : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre1 : ((∑ m ∈ Finset.range 20, (x:ℂ)^m/(m.factorial:ℂ))).re =
      ∑ m ∈ Finset.range 20, ((x:ℂ)^m/(m.factorial:ℂ)).re := by
    simpa using map_sum Complex.reCLM (fun m => (x:ℂ)^m/(m.factorial:ℂ)) (Finset.range 20)
  have hre : ((∑ m ∈ Finset.range 20, (x:ℂ)^m/(m.factorial:ℂ))).re =
      1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320
      + x^9/362880 + x^10/3628800 + x^11/39916800 + x^12/479001600 + x^13/6227020800
      + x^14/87178291200 + x^15/1307674368000 + x^16/20922789888000 + x^17/355687428096000
      + x^18/6402373705728000 + x^19/121645100408832000 := by
    rw [hre1]
    have hsum : (∑ m ∈ Finset.range 20, ((x:ℂ)^m/(m.factorial:ℂ)).re) =
        ∑ m ∈ Finset.range 20, x^m/(m.factorial:ℝ) := Finset.sum_congr rfl (fun m _ => hterm m)
    rw [hsum]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h1 : |Real.exp x - (∑ m ∈ Finset.range 20, (x:ℂ)^m/(m.factorial:ℂ)).re| ≤
      ‖Complex.exp (x:ℂ) - ∑ m ∈ Finset.range 20, (x:ℂ)^m/(m.factorial:ℂ)‖ := by
    rw [show Real.exp x = (Complex.exp (x:ℂ)).re from (Complex.exp_ofReal_re x).symm,
      ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  rw [hre] at h1
  refine h1.trans (h.trans ?_)
  have hx3 : ‖(x:ℂ)‖ ^ 20 ≤ 3^20 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 20
  have hf : (0:ℝ) < (Nat.factorial 20 : ℝ) := by positivity
  have h3 : (3:ℝ)^20 / (Nat.factorial 20 : ℝ) * 2 ≤ 1/100000000 := by
    norm_num [Nat.factorial]
  have hgoal : ‖(x:ℂ)‖ ^ 20 / (Nat.factorial 20 : ℝ) * 2 ≤ 1/100000000 := by
    have hle : ‖(x:ℂ)‖ ^ 20 / (Nat.factorial 20 : ℝ) * 2 ≤ 3^20 / (Nat.factorial 20 : ℝ) * 2 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact div_le_div_of_nonneg_right hx3 (le_of_lt hf)
    linarith
  exact hgoal

/-- Complex cosine Taylor bound to order sixteen, valid on `‖x‖ ≤ 4`. -/
private lemma cos_taylor_c (x : ℂ) (hx : ‖x‖ ≤ 4) :
    ‖Complex.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
      + x^12/479001600 - x^14/87178291200 + x^16/20922789888000)‖ ≤ 1/10000 := by
  have key : Complex.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
      + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) =
      (Complex.exp (-x * Complex.I) - ∑ m ∈ Finset.range 18, (-x * Complex.I)^m / m.factorial) / 2 +
      (Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 18, (x * Complex.I)^m / m.factorial) / 2 := by
    simp [Complex.cos, field, Finset.sum_range_succ, Nat.factorial]
    grind [Complex.I_sq, Complex.I_mul_I]
  rw [key]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖(Complex.exp (-x * Complex.I) - ∑ m ∈ Finset.range 18, (-x * Complex.I)^m / m.factorial) / 2‖
      ≤ ‖x‖ ^ 18 / (Nat.factorial 18 : ℝ) := by
    rw [norm_div]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have e : ‖Complex.exp (-x * Complex.I) - ∑ m ∈ Finset.range 18, (-x * Complex.I)^m / m.factorial‖
        ≤ ‖-x * Complex.I‖ ^ 18 / (Nat.factorial 18 : ℝ) * 2 := by
      apply Complex.exp_bound'
      have hh : ‖-x * Complex.I‖ = ‖x‖ := by simp
      rw [hh]; push_cast; linarith
    have hh : ‖-x * Complex.I‖ = ‖x‖ := by simp
    rw [hh] at e
    linarith
  have hB : ‖(Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 18, (x * Complex.I)^m / m.factorial) / 2‖
      ≤ ‖x‖ ^ 18 / (Nat.factorial 18 : ℝ) := by
    rw [norm_div]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have e : ‖Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 18, (x * Complex.I)^m / m.factorial‖
        ≤ ‖x * Complex.I‖ ^ 18 / (Nat.factorial 18 : ℝ) * 2 := by
      apply Complex.exp_bound'
      have hh : ‖x * Complex.I‖ = ‖x‖ := by simp
      rw [hh]; push_cast; linarith
    have hh : ‖x * Complex.I‖ = ‖x‖ := by simp
    rw [hh] at e
    linarith
  have hnum2 : 2 * (4:ℝ)^18 / (Nat.factorial 18 : ℝ) ≤ 1/10000 := by
    norm_num [Nat.factorial]
  have hmono : ‖x‖ ^ 18 / (Nat.factorial 18 : ℝ) ≤ 4^18 / (Nat.factorial 18 : ℝ) := by
    gcongr
  linarith

/-- Complex sine Taylor bound to order fifteen, valid on `‖x‖ ≤ 4`. -/
private lemma sin_taylor_c (x : ℂ) (hx : ‖x‖ ≤ 4) :
    ‖Complex.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
      + x^13/6227020800 - x^15/1307674368000)‖ ≤ 1/10000 := by
  have key : Complex.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
      + x^13/6227020800 - x^15/1307674368000) =
      (Complex.exp (-x * Complex.I) - ∑ m ∈ Finset.range 17, (-x * Complex.I)^m / m.factorial)
        * Complex.I / 2 -
      (Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 17, (x * Complex.I)^m / m.factorial)
        * Complex.I / 2 := by
    simp [Complex.sin, field, Finset.sum_range_succ, Nat.factorial]
    grind [Complex.I_sq, Complex.I_mul_I]
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  have hA : ‖(Complex.exp (-x * Complex.I) - ∑ m ∈ Finset.range 17, (-x * Complex.I)^m / m.factorial)
      * Complex.I / 2‖ ≤ ‖x‖ ^ 17 / (Nat.factorial 17 : ℝ) := by
    rw [norm_div, norm_mul]
    have hI : ‖Complex.I‖ = 1 := by simp
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [hI, h2, mul_one]
    have e : ‖Complex.exp (-x * Complex.I) - ∑ m ∈ Finset.range 17, (-x * Complex.I)^m / m.factorial‖
        ≤ ‖-x * Complex.I‖ ^ 17 / (Nat.factorial 17 : ℝ) * 2 := by
      apply Complex.exp_bound'
      have hh : ‖-x * Complex.I‖ = ‖x‖ := by simp
      rw [hh]; push_cast; linarith
    have hh : ‖-x * Complex.I‖ = ‖x‖ := by simp
    rw [hh] at e
    linarith
  have hB : ‖(Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 17, (x * Complex.I)^m / m.factorial)
      * Complex.I / 2‖ ≤ ‖x‖ ^ 17 / (Nat.factorial 17 : ℝ) := by
    rw [norm_div, norm_mul]
    have hI : ‖Complex.I‖ = 1 := by simp
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [hI, h2, mul_one]
    have e : ‖Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 17, (x * Complex.I)^m / m.factorial‖
        ≤ ‖x * Complex.I‖ ^ 17 / (Nat.factorial 17 : ℝ) * 2 := by
      apply Complex.exp_bound'
      have hh : ‖x * Complex.I‖ = ‖x‖ := by simp
      rw [hh]; push_cast; linarith
    have hh : ‖x * Complex.I‖ = ‖x‖ := by simp
    rw [hh] at e
    linarith
  have hnum2 : 2 * (4:ℝ)^17 / (Nat.factorial 17 : ℝ) ≤ 1/10000 := by
    norm_num [Nat.factorial]
  have hmono : ‖x‖ ^ 17 / (Nat.factorial 17 : ℝ) ≤ 4^17 / (Nat.factorial 17 : ℝ) := by
    gcongr
  linarith

/-- Real cosine Taylor bound to order sixteen on `|x| ≤ 4`. -/
private lemma cos_taylor_real (x : ℝ) (hx : |x| ≤ 4) :
    |Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
      + x^12/479001600 - x^14/87178291200 + x^16/20922789888000)| ≤ 1/10000 := by
  have h := cos_taylor_c (x:ℂ) (by simpa using hx)
  have hcast : ((1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
      + x^12/479001600 - x^14/87178291200 + x^16/20922789888000 : ℝ) : ℂ) =
      1 - (x:ℂ)^2/2 + (x:ℂ)^4/24 - (x:ℂ)^6/720 + (x:ℂ)^8/40320 - (x:ℂ)^10/3628800
      + (x:ℂ)^12/479001600 - (x:ℂ)^14/87178291200 + (x:ℂ)^16/20922789888000 := by
    push_cast
    ring
  have hre : (Complex.cos (x:ℂ) - (1 - (x:ℂ)^2/2 + (x:ℂ)^4/24 - (x:ℂ)^6/720 + (x:ℂ)^8/40320
      - (x:ℂ)^10/3628800 + (x:ℂ)^12/479001600 - (x:ℂ)^14/87178291200
      + (x:ℂ)^16/20922789888000)).re =
      Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
        + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) := by
    rw [← hcast, Complex.sub_re, Complex.cos_ofReal_re, Complex.ofReal_re]
  calc |Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
        + x^12/479001600 - x^14/87178291200 + x^16/20922789888000)|
      = |(Complex.cos (x:ℂ) - (1 - (x:ℂ)^2/2 + (x:ℂ)^4/24 - (x:ℂ)^6/720 + (x:ℂ)^8/40320
        - (x:ℂ)^10/3628800 + (x:ℂ)^12/479001600 - (x:ℂ)^14/87178291200
        + (x:ℂ)^16/20922789888000)).re| := by rw [hre]
    _ ≤ ‖Complex.cos (x:ℂ) - (1 - (x:ℂ)^2/2 + (x:ℂ)^4/24 - (x:ℂ)^6/720 + (x:ℂ)^8/40320
        - (x:ℂ)^10/3628800 + (x:ℂ)^12/479001600 - (x:ℂ)^14/87178291200
        + (x:ℂ)^16/20922789888000)‖ := Complex.abs_re_le_norm _
    _ ≤ 1/10000 := h

/-- Real sine Taylor bound to order fifteen on `|x| ≤ 4`. -/
private lemma sin_taylor_real (x : ℝ) (hx : |x| ≤ 4) :
    |Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
      + x^13/6227020800 - x^15/1307674368000)| ≤ 1/10000 := by
  have h := sin_taylor_c (x:ℂ) (by simpa using hx)
  have hcast : ((x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
      + x^13/6227020800 - x^15/1307674368000 : ℝ) : ℂ) =
      (x:ℂ) - (x:ℂ)^3/6 + (x:ℂ)^5/120 - (x:ℂ)^7/5040 + (x:ℂ)^9/362880 - (x:ℂ)^11/39916800
      + (x:ℂ)^13/6227020800 - (x:ℂ)^15/1307674368000 := by
    push_cast
    ring
  have hre : (Complex.sin (x:ℂ) - ((x:ℂ) - (x:ℂ)^3/6 + (x:ℂ)^5/120 - (x:ℂ)^7/5040
      + (x:ℂ)^9/362880 - (x:ℂ)^11/39916800 + (x:ℂ)^13/6227020800
      - (x:ℂ)^15/1307674368000)).re =
      Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
        + x^13/6227020800 - x^15/1307674368000) := by
    rw [← hcast, Complex.sub_re, Complex.sin_ofReal_re, Complex.ofReal_re]
  calc |Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
        + x^13/6227020800 - x^15/1307674368000)|
      = |(Complex.sin (x:ℂ) - ((x:ℂ) - (x:ℂ)^3/6 + (x:ℂ)^5/120 - (x:ℂ)^7/5040
        + (x:ℂ)^9/362880 - (x:ℂ)^11/39916800 + (x:ℂ)^13/6227020800
        - (x:ℂ)^15/1307674368000)).re| := by rw [hre]
    _ ≤ ‖Complex.sin (x:ℂ) - ((x:ℂ) - (x:ℂ)^3/6 + (x:ℂ)^5/120 - (x:ℂ)^7/5040
        + (x:ℂ)^9/362880 - (x:ℂ)^11/39916800 + (x:ℂ)^13/6227020800
        - (x:ℂ)^15/1307674368000)‖ := Complex.abs_re_le_norm _
    _ ≤ 1/10000 := h

/-- Real part of `exp (a + b i)`. -/
private lemma exp_split_re (a b : ℝ) :
    (Complex.exp ((a:ℂ) + (b:ℂ) * Complex.I)).re = Real.exp a * Real.cos b := by
  rw [show Complex.exp ((a:ℂ) + (b:ℂ) * Complex.I) =
      (Real.exp a : ℂ) * ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) from by
    rw [Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]]
  simp [Complex.exp_ofReal_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Imaginary part of `exp (a + b i)`. -/
private lemma exp_split_im (a b : ℝ) :
    (Complex.exp ((a:ℂ) + (b:ℂ) * Complex.I)).im = Real.exp a * Real.sin b := by
  rw [show Complex.exp ((a:ℂ) + (b:ℂ) * Complex.I) =
      (Real.exp a : ℂ) * ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) from by
    rw [Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]]
  simp [Complex.exp_ofReal_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Real and imaginary parts of `1/n^u` for `u = σ + y i`. -/
private lemma cpow_inv_re (n : ℕ) (hn : 1 ≤ n) (σ y : ℝ) :
    (1/(n:ℂ)^((σ:ℂ) + y*Complex.I)).re = (n:ℝ)^(-σ) * Real.cos (y * Real.log n) := by
  have hn0 : (n:ℂ) ≠ 0 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    exact_mod_cast h.ne'
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hpos)).symm
  have h1 : 1/(n:ℂ)^((σ:ℂ) + y*Complex.I) =
      Complex.exp (((-σ * Real.log n : ℝ) : ℂ) + ((-(y * Real.log n) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog, div_eq_mul_inv, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [h1, exp_split_re, Real.rpow_def_of_pos hpos, Real.cos_neg]
  ring

private lemma cpow_inv_im (n : ℕ) (hn : 1 ≤ n) (σ y : ℝ) :
    (1/(n:ℂ)^((σ:ℂ) + y*Complex.I)).im = -((n:ℝ)^(-σ) * Real.sin (y * Real.log n)) := by
  have hn0 : (n:ℂ) ≠ 0 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    exact_mod_cast h.ne'
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hpos)).symm
  have h1 : 1/(n:ℂ)^((σ:ℂ) + y*Complex.I) =
      Complex.exp (((-σ * Real.log n : ℝ) : ℂ) + ((-(y * Real.log n) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog, div_eq_mul_inv, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [h1, exp_split_im, Real.rpow_def_of_pos hpos, Real.sin_neg]
  ring

/-- Interval product, both factors positive. -/
private lemma mul_bounds_pos (p c pl pu cl cu : ℝ) (hp1 : pl ≤ p) (hp2 : p ≤ pu) (hpl : 0 < pl)
    (hc1 : cl ≤ c) (hc2 : c ≤ cu) (hcl : 0 ≤ cl) : pl * cl ≤ p * c ∧ p * c ≤ pu * cu := by
  have hp0 : 0 ≤ p := le_trans (le_of_lt hpl) hp1
  have hpu : 0 ≤ pu := le_trans hp0 hp2
  constructor
  · have h1 : pl * cl ≤ pl * c := mul_le_mul_of_nonneg_left hc1 (le_of_lt hpl)
    have h2 : pl * c ≤ p * c := mul_le_mul_of_nonneg_right hp1 (le_trans hcl hc1)
    linarith
  · have h1 : p * c ≤ pu * c := mul_le_mul_of_nonneg_right hp2 (le_trans hcl hc1)
    have h2 : pu * c ≤ pu * cu := mul_le_mul_of_nonneg_left hc2 hpu
    linarith

/-- Interval product, second factor nonpositive. -/
private lemma mul_bounds_neg (p c pl pu cl cu : ℝ) (hp1 : pl ≤ p) (hp2 : p ≤ pu) (hpl : 0 < pl)
    (hc1 : cl ≤ c) (hc2 : c ≤ cu) (hcu : cu ≤ 0) : pu * cl ≤ p * c ∧ p * c ≤ pl * cu := by
  have hp0 : 0 ≤ p := le_trans (le_of_lt hpl) hp1
  have hpu : 0 ≤ pu := le_trans hp0 hp2
  constructor
  · have h1 : pu * cl ≤ pu * c := mul_le_mul_of_nonneg_left hc1 hpu
    have h2 : pu * c ≤ p * c := mul_le_mul_of_nonpos_right hp2 (le_trans hc2 hcu)
    linarith
  · have h1 : p * c ≤ pl * c := mul_le_mul_of_nonpos_right hp1 (le_trans hc2 hcu)
    have h2 : pl * c ≤ pl * cu := mul_le_mul_of_nonneg_left hc2 (le_of_lt hpl)
    linarith

/-- A complex number with both parts at least `78/100` has norm at least `11/10`. -/
private lemma norm_ge_of_re_im (z : ℂ) (hr : (78/100:ℝ) ≤ z.re) (hi : (78/100:ℝ) ≤ z.im) :
    (11/10 : ℝ) ≤ ‖z‖ := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : (11/10 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [h]; nlinarith
  nlinarith [norm_nonneg z]

/-- A complex number with real part at least `78/100` and imaginary part at most `-78/100`
has norm at least `11/10`. -/
private lemma norm_ge_of_re_im_neg (z : ℂ) (hr : (78/100:ℝ) ≤ z.re) (hi : (78/100:ℝ) ≤ -z.im) :
    (11/10 : ℝ) ≤ ‖z‖ := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : (11/10 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [h]; nlinarith
  nlinarith [norm_nonneg z]

/-! ### Bounds on `log n` for `2 ≤ n ≤ 10` -/

private lemma log_bounds_2 : (693147/1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (173287/250000 : ℝ) := by
  have hp : (0:ℝ) < 2 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (693147/1000000 : ℝ) (by norm_num)
    have px : (1 + (693147/1000000 : ℝ) + (693147/1000000 : ℝ)^2/2 + (693147/1000000 : ℝ)^3/6 + (693147/1000000 : ℝ)^4/24 + (693147/1000000 : ℝ)^5/120 + (693147/1000000 : ℝ)^6/720 + (693147/1000000 : ℝ)^7/5040 + (693147/1000000 : ℝ)^8/40320 + (693147/1000000 : ℝ)^9/362880 + (693147/1000000 : ℝ)^10/3628800 + (693147/1000000 : ℝ)^11/39916800 + (693147/1000000 : ℝ)^12/479001600 + (693147/1000000 : ℝ)^13/6227020800 + (693147/1000000 : ℝ)^14/87178291200 + (693147/1000000 : ℝ)^15/1307674368000 + (693147/1000000 : ℝ)^16/20922789888000 + (693147/1000000 : ℝ)^17/355687428096000 + (693147/1000000 : ℝ)^18/6402373705728000 + (693147/1000000 : ℝ)^19/121645100408832000) = (3424255381716579733167663772056406486677501902405446156339422186565915596430632869694779392545656036921046384982713212641807/1712128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (3424255381716579733167663772056406486677501902405446156339422186565915596430632869694779392545656036921046384982713212641807/1712128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (2:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (173287/250000 : ℝ) (by norm_num)
    have px : (1 + (173287/250000 : ℝ) + (173287/250000 : ℝ)^2/2 + (173287/250000 : ℝ)^3/6 + (173287/250000 : ℝ)^4/24 + (173287/250000 : ℝ)^5/120 + (173287/250000 : ℝ)^6/720 + (173287/250000 : ℝ)^7/5040 + (173287/250000 : ℝ)^8/40320 + (173287/250000 : ℝ)^9/362880 + (173287/250000 : ℝ)^10/3628800 + (173287/250000 : ℝ)^11/39916800 + (173287/250000 : ℝ)^12/479001600 + (173287/250000 : ℝ)^13/6227020800 + (173287/250000 : ℝ)^14/87178291200 + (173287/250000 : ℝ)^15/1307674368000 + (173287/250000 : ℝ)^16/20922789888000 + (173287/250000 : ℝ)^17/355687428096000 + (173287/250000 : ℝ)^18/6402373705728000 + (173287/250000 : ℝ)^19/121645100408832000) = (885085319821814286942520294249658926953751862044288061871255938173798024001113916245689956719552938486644212188796227623/442542297273874282836914062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (2:ℝ) ≤ (885085319821814286942520294249658926953751862044288061871255938173798024001113916245689956719552938486644212188796227623/442542297273874282836914062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_3 : (274653/250000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1098613/1000000 : ℝ) := by
  have hp : (0:ℝ) < 3 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (274653/250000 : ℝ) (by norm_num)
    have px : (1 + (274653/250000 : ℝ) + (274653/250000 : ℝ)^2/2 + (274653/250000 : ℝ)^3/6 + (274653/250000 : ℝ)^4/24 + (274653/250000 : ℝ)^5/120 + (274653/250000 : ℝ)^6/720 + (274653/250000 : ℝ)^7/5040 + (274653/250000 : ℝ)^8/40320 + (274653/250000 : ℝ)^9/362880 + (274653/250000 : ℝ)^10/3628800 + (274653/250000 : ℝ)^11/39916800 + (274653/250000 : ℝ)^12/479001600 + (274653/250000 : ℝ)^13/6227020800 + (274653/250000 : ℝ)^14/87178291200 + (274653/250000 : ℝ)^15/1307674368000 + (274653/250000 : ℝ)^16/20922789888000 + (274653/250000 : ℝ)^17/355687428096000 + (274653/250000 : ℝ)^18/6402373705728000 + (274653/250000 : ℝ)^19/121645100408832000) = (202351243496133657175893579876809131541896939633148930668443911754174942923449418774456537965203904229513649155043797/67450433969497680664062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (202351243496133657175893579876809131541896939633148930668443911754174942923449418774456537965203904229513649155043797/67450433969497680664062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (3:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (1098613/1000000 : ℝ) (by norm_num)
    have px : (1 + (1098613/1000000 : ℝ) + (1098613/1000000 : ℝ)^2/2 + (1098613/1000000 : ℝ)^3/6 + (1098613/1000000 : ℝ)^4/24 + (1098613/1000000 : ℝ)^5/120 + (1098613/1000000 : ℝ)^6/720 + (1098613/1000000 : ℝ)^7/5040 + (1098613/1000000 : ℝ)^8/40320 + (1098613/1000000 : ℝ)^9/362880 + (1098613/1000000 : ℝ)^10/3628800 + (1098613/1000000 : ℝ)^11/39916800 + (1098613/1000000 : ℝ)^12/479001600 + (1098613/1000000 : ℝ)^13/6227020800 + (1098613/1000000 : ℝ)^14/87178291200 + (1098613/1000000 : ℝ)^15/1307674368000 + (1098613/1000000 : ℝ)^16/20922789888000 + (1098613/1000000 : ℝ)^17/355687428096000 + (1098613/1000000 : ℝ)^18/6402373705728000 + (1098613/1000000 : ℝ)^19/121645100408832000) = (364935560816705988823877836614299032189423788717078501761183329473704706755488205485032349404714451662251886186655969370067444259277/121645100408832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (3:ℝ) ≤ (364935560816705988823877836614299032189423788717078501761183329473704706755488205485032349404714451662251886186655969370067444259277/121645100408832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_4 : (693147/500000 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ (277259/200000 : ℝ) := by
  have hp : (0:ℝ) < 4 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (693147/500000 : ℝ) (by norm_num)
    have px : (1 + (693147/500000 : ℝ) + (693147/500000 : ℝ)^2/2 + (693147/500000 : ℝ)^3/6 + (693147/500000 : ℝ)^4/24 + (693147/500000 : ℝ)^5/120 + (693147/500000 : ℝ)^6/720 + (693147/500000 : ℝ)^7/5040 + (693147/500000 : ℝ)^8/40320 + (693147/500000 : ℝ)^9/362880 + (693147/500000 : ℝ)^10/3628800 + (693147/500000 : ℝ)^11/39916800 + (693147/500000 : ℝ)^12/479001600 + (693147/500000 : ℝ)^13/6227020800 + (693147/500000 : ℝ)^14/87178291200 + (693147/500000 : ℝ)^15/1307674368000 + (693147/500000 : ℝ)^16/20922789888000 + (693147/500000 : ℝ)^17/355687428096000 + (693147/500000 : ℝ)^18/6402373705728000 + (693147/500000 : ℝ)^19/121645100408832000) = (222062419808828751982950928478863387786460730199239949538802151940768901949638215039828872100806489094234807175483410719/55515625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (222062419808828751982950928478863387786460730199239949538802151940768901949638215039828872100806489094234807175483410719/55515625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (4:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (277259/200000 : ℝ) (by norm_num)
    have px : (1 + (277259/200000 : ℝ) + (277259/200000 : ℝ)^2/2 + (277259/200000 : ℝ)^3/6 + (277259/200000 : ℝ)^4/24 + (277259/200000 : ℝ)^5/120 + (277259/200000 : ℝ)^6/720 + (277259/200000 : ℝ)^7/5040 + (277259/200000 : ℝ)^8/40320 + (277259/200000 : ℝ)^9/362880 + (277259/200000 : ℝ)^10/3628800 + (277259/200000 : ℝ)^11/39916800 + (277259/200000 : ℝ)^12/479001600 + (277259/200000 : ℝ)^13/6227020800 + (277259/200000 : ℝ)^14/87178291200 + (277259/200000 : ℝ)^15/1307674368000 + (277259/200000 : ℝ)^16/20922789888000 + (277259/200000 : ℝ)^17/355687428096000 + (277259/200000 : ℝ)^18/6402373705728000 + (277259/200000 : ℝ)^19/121645100408832000) = (25510842859623152928566202608984757465542217779821672559582128352886586767736847300862463422653945772684917947594252339/6377706640314571161600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (4:ℝ) ≤ (25510842859623152928566202608984757465542217779821672559582128352886586767736847300862463422653945772684917947594252339/6377706640314571161600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_5 : (1609437/1000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (804719/500000 : ℝ) := by
  have hp : (0:ℝ) < 5 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (1609437/1000000 : ℝ) (by norm_num)
    have px : (1 + (1609437/1000000 : ℝ) + (1609437/1000000 : ℝ)^2/2 + (1609437/1000000 : ℝ)^3/6 + (1609437/1000000 : ℝ)^4/24 + (1609437/1000000 : ℝ)^5/120 + (1609437/1000000 : ℝ)^6/720 + (1609437/1000000 : ℝ)^7/5040 + (1609437/1000000 : ℝ)^8/40320 + (1609437/1000000 : ℝ)^9/362880 + (1609437/1000000 : ℝ)^10/3628800 + (1609437/1000000 : ℝ)^11/39916800 + (1609437/1000000 : ℝ)^12/479001600 + (1609437/1000000 : ℝ)^13/6227020800 + (1609437/1000000 : ℝ)^14/87178291200 + (1609437/1000000 : ℝ)^15/1307674368000 + (1609437/1000000 : ℝ)^16/20922789888000 + (1609437/1000000 : ℝ)^17/355687428096000 + (1609437/1000000 : ℝ)^18/6402373705728000 + (1609437/1000000 : ℝ)^19/121645100408832000) = (92703085974504445369059740687039351329423606358123604145607514492183965685744023617072645523318051848221953324404172967691502693/18540634112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (92703085974504445369059740687039351329423606358123604145607514492183965685744023617072645523318051848221953324404172967691502693/18540634112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (5:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (804719/500000 : ℝ) (by norm_num)
    have px : (1 + (804719/500000 : ℝ) + (804719/500000 : ℝ)^2/2 + (804719/500000 : ℝ)^3/6 + (804719/500000 : ℝ)^4/24 + (804719/500000 : ℝ)^5/120 + (804719/500000 : ℝ)^6/720 + (804719/500000 : ℝ)^7/5040 + (804719/500000 : ℝ)^8/40320 + (804719/500000 : ℝ)^9/362880 + (804719/500000 : ℝ)^10/3628800 + (804719/500000 : ℝ)^11/39916800 + (804719/500000 : ℝ)^12/479001600 + (804719/500000 : ℝ)^13/6227020800 + (804719/500000 : ℝ)^14/87178291200 + (804719/500000 : ℝ)^15/1307674368000 + (804719/500000 : ℝ)^16/20922789888000 + (804719/500000 : ℝ)^17/355687428096000 + (804719/500000 : ℝ)^18/6402373705728000 + (804719/500000 : ℝ)^19/121645100408832000) = (1160098181350660052025848724632132617134728444163371551566252926905559146619601571299425097602679170283706990173321808990735279/232019615953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (5:ℝ) ≤ (1160098181350660052025848724632132617134728444163371551566252926905559146619601571299425097602679170283706990173321808990735279/232019615953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_6 : (1791759/1000000 : ℝ) ≤ Real.log 6 ∧ Real.log 6 ≤ (22397/12500 : ℝ) := by
  have hp : (0:ℝ) < 6 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (1791759/1000000 : ℝ) (by norm_num)
    have px : (1 + (1791759/1000000 : ℝ) + (1791759/1000000 : ℝ)^2/2 + (1791759/1000000 : ℝ)^3/6 + (1791759/1000000 : ℝ)^4/24 + (1791759/1000000 : ℝ)^5/120 + (1791759/1000000 : ℝ)^6/720 + (1791759/1000000 : ℝ)^7/5040 + (1791759/1000000 : ℝ)^8/40320 + (1791759/1000000 : ℝ)^9/362880 + (1791759/1000000 : ℝ)^10/3628800 + (1791759/1000000 : ℝ)^11/39916800 + (1791759/1000000 : ℝ)^12/479001600 + (1791759/1000000 : ℝ)^13/6227020800 + (1791759/1000000 : ℝ)^14/87178291200 + (1791759/1000000 : ℝ)^15/1307674368000 + (1791759/1000000 : ℝ)^16/20922789888000 + (1791759/1000000 : ℝ)^17/355687428096000 + (1791759/1000000 : ℝ)^18/6402373705728000 + (1791759/1000000 : ℝ)^19/121645100408832000) = (6543750145488069458414292060179366552294798310984204261037487804496133691636667109730411793096572012781437912589090775003218847/1090625536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (6543750145488069458414292060179366552294798310984204261037487804496133691636667109730411793096572012781437912589090775003218847/1090625536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (6:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (22397/12500 : ℝ) (by norm_num)
    have px : (1 + (22397/12500 : ℝ) + (22397/12500 : ℝ)^2/2 + (22397/12500 : ℝ)^3/6 + (22397/12500 : ℝ)^4/24 + (22397/12500 : ℝ)^5/120 + (22397/12500 : ℝ)^6/720 + (22397/12500 : ℝ)^7/5040 + (22397/12500 : ℝ)^8/40320 + (22397/12500 : ℝ)^9/362880 + (22397/12500 : ℝ)^10/3628800 + (22397/12500 : ℝ)^11/39916800 + (22397/12500 : ℝ)^12/479001600 + (22397/12500 : ℝ)^13/6227020800 + (22397/12500 : ℝ)^14/87178291200 + (22397/12500 : ℝ)^15/1307674368000 + (22397/12500 : ℝ)^16/20922789888000 + (22397/12500 : ℝ)^17/355687428096000 + (22397/12500 : ℝ)^18/6402373705728000 + (22397/12500 : ℝ)^19/121645100408832000) = (506449736209452019747774083540876427027730132953418600635676992333876367494525831059791941014433/84408244566702705924399197101593017578125000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (6:ℝ) ≤ (506449736209452019747774083540876427027730132953418600635676992333876367494525831059791941014433/84408244566702705924399197101593017578125000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_7 : (194591/100000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1945911/1000000 : ℝ) := by
  have hp : (0:ℝ) < 7 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (194591/100000 : ℝ) (by norm_num)
    have px : (1 + (194591/100000 : ℝ) + (194591/100000 : ℝ)^2/2 + (194591/100000 : ℝ)^3/6 + (194591/100000 : ℝ)^4/24 + (194591/100000 : ℝ)^5/120 + (194591/100000 : ℝ)^6/720 + (194591/100000 : ℝ)^7/5040 + (194591/100000 : ℝ)^8/40320 + (194591/100000 : ℝ)^9/362880 + (194591/100000 : ℝ)^10/3628800 + (194591/100000 : ℝ)^11/39916800 + (194591/100000 : ℝ)^12/479001600 + (194591/100000 : ℝ)^13/6227020800 + (194591/100000 : ℝ)^14/87178291200 + (194591/100000 : ℝ)^15/1307674368000 + (194591/100000 : ℝ)^16/20922789888000 + (194591/100000 : ℝ)^17/355687428096000 + (194591/100000 : ℝ)^18/6402373705728000 + (194591/100000 : ℝ)^19/121645100408832000) = (2183373271638103096076698640752313311099033544172044755036421287162291368883829909721920057056320484757090052649/311910513868800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (2183373271638103096076698640752313311099033544172044755036421287162291368883829909721920057056320484757090052649/311910513868800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (7:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (1945911/1000000 : ℝ) (by norm_num)
    have px : (1 + (1945911/1000000 : ℝ) + (1945911/1000000 : ℝ)^2/2 + (1945911/1000000 : ℝ)^3/6 + (1945911/1000000 : ℝ)^4/24 + (1945911/1000000 : ℝ)^5/120 + (1945911/1000000 : ℝ)^6/720 + (1945911/1000000 : ℝ)^7/5040 + (1945911/1000000 : ℝ)^8/40320 + (1945911/1000000 : ℝ)^9/362880 + (1945911/1000000 : ℝ)^10/3628800 + (1945911/1000000 : ℝ)^11/39916800 + (1945911/1000000 : ℝ)^12/479001600 + (1945911/1000000 : ℝ)^13/6227020800 + (1945911/1000000 : ℝ)^14/87178291200 + (1945911/1000000 : ℝ)^15/1307674368000 + (1945911/1000000 : ℝ)^16/20922789888000 + (1945911/1000000 : ℝ)^17/355687428096000 + (1945911/1000000 : ℝ)^18/6402373705728000 + (1945911/1000000 : ℝ)^19/121645100408832000) = (694035022585136366447169354858107913626239086874467908055489695776285735758195738363607727735806392413864260197285967086323813/99147776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (7:ℝ) ≤ (694035022585136366447169354858107913626239086874467908055489695776285735758195738363607727735806392413864260197285967086323813/99147776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_8 : (2079441/1000000 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ (1039721/500000 : ℝ) := by
  have hp : (0:ℝ) < 8 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (2079441/1000000 : ℝ) (by norm_num)
    have px : (1 + (2079441/1000000 : ℝ) + (2079441/1000000 : ℝ)^2/2 + (2079441/1000000 : ℝ)^3/6 + (2079441/1000000 : ℝ)^4/24 + (2079441/1000000 : ℝ)^5/120 + (2079441/1000000 : ℝ)^6/720 + (2079441/1000000 : ℝ)^7/5040 + (2079441/1000000 : ℝ)^8/40320 + (2079441/1000000 : ℝ)^9/362880 + (2079441/1000000 : ℝ)^10/3628800 + (2079441/1000000 : ℝ)^11/39916800 + (2079441/1000000 : ℝ)^12/479001600 + (2079441/1000000 : ℝ)^13/6227020800 + (2079441/1000000 : ℝ)^14/87178291200 + (2079441/1000000 : ℝ)^15/1307674368000 + (2079441/1000000 : ℝ)^16/20922789888000 + (2079441/1000000 : ℝ)^17/355687428096000 + (2079441/1000000 : ℝ)^18/6402373705728000 + (2079441/1000000 : ℝ)^19/121645100408832000) = (232849281870174711526866925633666416367455942412591952573124421972807844718249784720483269727603557687322548225449521124964773/29106176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (232849281870174711526866925633666416367455942412591952573124421972807844718249784720483269727603557687322548225449521124964773/29106176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (8:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (1039721/500000 : ℝ) (by norm_num)
    have px : (1 + (1039721/500000 : ℝ) + (1039721/500000 : ℝ)^2/2 + (1039721/500000 : ℝ)^3/6 + (1039721/500000 : ℝ)^4/24 + (1039721/500000 : ℝ)^5/120 + (1039721/500000 : ℝ)^6/720 + (1039721/500000 : ℝ)^7/5040 + (1039721/500000 : ℝ)^8/40320 + (1039721/500000 : ℝ)^9/362880 + (1039721/500000 : ℝ)^10/3628800 + (1039721/500000 : ℝ)^11/39916800 + (1039721/500000 : ℝ)^12/479001600 + (1039721/500000 : ℝ)^13/6227020800 + (1039721/500000 : ℝ)^14/87178291200 + (1039721/500000 : ℝ)^15/1307674368000 + (1039721/500000 : ℝ)^16/20922789888000 + (1039721/500000 : ℝ)^17/355687428096000 + (1039721/500000 : ℝ)^18/6402373705728000 + (1039721/500000 : ℝ)^19/121645100408832000) = (1856157778339100799812025431655496237645852896307221460685944814440218810357894167068888542197593626411560997587663777056933081/232019615953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (8:ℝ) ≤ (1856157778339100799812025431655496237645852896307221460685944814440218810357894167068888542197593626411560997587663777056933081/232019615953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_9 : (274653/125000 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ (87889/40000 : ℝ) := by
  have hp : (0:ℝ) < 9 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (274653/125000 : ℝ) (by norm_num)
    have px : (1 + (274653/125000 : ℝ) + (274653/125000 : ℝ)^2/2 + (274653/125000 : ℝ)^3/6 + (274653/125000 : ℝ)^4/24 + (274653/125000 : ℝ)^5/120 + (274653/125000 : ℝ)^6/720 + (274653/125000 : ℝ)^7/5040 + (274653/125000 : ℝ)^8/40320 + (274653/125000 : ℝ)^9/362880 + (274653/125000 : ℝ)^10/3628800 + (274653/125000 : ℝ)^11/39916800 + (274653/125000 : ℝ)^12/479001600 + (274653/125000 : ℝ)^13/6227020800 + (274653/125000 : ℝ)^14/87178291200 + (274653/125000 : ℝ)^15/1307674368000 + (274653/125000 : ℝ)^16/20922789888000 + (274653/125000 : ℝ)^17/355687428096000 + (274653/125000 : ℝ)^18/6402373705728000 + (274653/125000 : ℝ)^19/121645100408832000) = (1157862768652268505761882535630389683026882281550185633326863048618256600058974623459980956046520350614863668797/128651493014331208541989326477050781250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (1157862768652268505761882535630389683026882281550185633326863048618256600058974623459980956046520350614863668797/128651493014331208541989326477050781250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (9:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (87889/40000 : ℝ) (by norm_num)
    have px : (1 + (87889/40000 : ℝ) + (87889/40000 : ℝ)^2/2 + (87889/40000 : ℝ)^3/6 + (87889/40000 : ℝ)^4/24 + (87889/40000 : ℝ)^5/120 + (87889/40000 : ℝ)^6/720 + (87889/40000 : ℝ)^7/5040 + (87889/40000 : ℝ)^8/40320 + (87889/40000 : ℝ)^9/362880 + (87889/40000 : ℝ)^10/3628800 + (87889/40000 : ℝ)^11/39916800 + (87889/40000 : ℝ)^12/479001600 + (87889/40000 : ℝ)^13/6227020800 + (87889/40000 : ℝ)^14/87178291200 + (87889/40000 : ℝ)^15/1307674368000 + (87889/40000 : ℝ)^16/20922789888000 + (87889/40000 : ℝ)^17/355687428096000 + (87889/40000 : ℝ)^18/6402373705728000 + (87889/40000 : ℝ)^19/121645100408832000) = (3009380825088474143120741805719121470749852814591918852208736959962063746670240465495372354896908495621809/334375505903724588517294080000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (9:ℝ) ≤ (3009380825088474143120741805719121470749852814591918852208736959962063746670240465495372354896908495621809/334375505903724588517294080000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

private lemma log_bounds_10 : (460517/200000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (1151293/500000 : ℝ) := by
  have hp : (0:ℝ) < 10 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    have h := exp_big (460517/200000 : ℝ) (by norm_num)
    have px : (1 + (460517/200000 : ℝ) + (460517/200000 : ℝ)^2/2 + (460517/200000 : ℝ)^3/6 + (460517/200000 : ℝ)^4/24 + (460517/200000 : ℝ)^5/120 + (460517/200000 : ℝ)^6/720 + (460517/200000 : ℝ)^7/5040 + (460517/200000 : ℝ)^8/40320 + (460517/200000 : ℝ)^9/362880 + (460517/200000 : ℝ)^10/3628800 + (460517/200000 : ℝ)^11/39916800 + (460517/200000 : ℝ)^12/479001600 + (460517/200000 : ℝ)^13/6227020800 + (460517/200000 : ℝ)^14/87178291200 + (460517/200000 : ℝ)^15/1307674368000 + (460517/200000 : ℝ)^16/20922789888000 + (460517/200000 : ℝ)^17/355687428096000 + (460517/200000 : ℝ)^18/6402373705728000 + (460517/200000 : ℝ)^19/121645100408832000) = (63777060472206919258127440395026458696521664520779848952170977171834636280583883550247103007418360548820687662104042653/6377706640314571161600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (63777060472206919258127440395026458696521664520779848952170977171834636280583883550247103007418360548820687662104042653/6377706640314571161600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (10:ℝ) := by norm_num
    linarith [abs_le.mp h |>.2]
  · rw [Real.log_le_iff_le_exp hp]
    have h := exp_big (1151293/500000 : ℝ) (by norm_num)
    have px : (1 + (1151293/500000 : ℝ) + (1151293/500000 : ℝ)^2/2 + (1151293/500000 : ℝ)^3/6 + (1151293/500000 : ℝ)^4/24 + (1151293/500000 : ℝ)^5/120 + (1151293/500000 : ℝ)^6/720 + (1151293/500000 : ℝ)^7/5040 + (1151293/500000 : ℝ)^8/40320 + (1151293/500000 : ℝ)^9/362880 + (1151293/500000 : ℝ)^10/3628800 + (1151293/500000 : ℝ)^11/39916800 + (1151293/500000 : ℝ)^12/479001600 + (1151293/500000 : ℝ)^13/6227020800 + (1151293/500000 : ℝ)^14/87178291200 + (1151293/500000 : ℝ)^15/1307674368000 + (1151293/500000 : ℝ)^16/20922789888000 + (1151293/500000 : ℝ)^17/355687428096000 + (1151293/500000 : ℝ)^18/6402373705728000 + (1151293/500000 : ℝ)^19/121645100408832000) = (600931951298124196118319893437070644408621522491149510772803464367855608261121573538234025659292333841134248262526284276337/60093140625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    rw [px] at h
    clear px
    have hP : (10:ℝ) ≤ (600931951298124196118319893437070644408621522491149510772803464367855608261121573538234025659292333841134248262526284276337/60093140625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith [abs_le.mp h |>.1]

/-! ### Bounds on `n^{-1/20}` -/

private lemma q_bounds_2 : (9659361/10000000 : ℝ) ≤ (2:ℝ)^(-(1/20 : ℝ)) ∧ (2:ℝ)^(-(1/20 : ℝ)) ≤ (1931873/2000000 : ℝ) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have hl := log_bounds_2
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 2)]
  have h1 : Real.exp (-(1/20) * (173287/250000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 2) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 2) ≤ Real.exp (-(1/20) * (693147/1000000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (173287/250000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (173287/250000 : ℝ)) + (-(1/20) * (173287/250000 : ℝ))^2/2 + (-(1/20) * (173287/250000 : ℝ))^3/6 + (-(1/20) * (173287/250000 : ℝ))^4/24 + (-(1/20) * (173287/250000 : ℝ))^5/120 + (-(1/20) * (173287/250000 : ℝ))^6/720 + (-(1/20) * (173287/250000 : ℝ))^7/5040 + (-(1/20) * (173287/250000 : ℝ))^8/40320 + (-(1/20) * (173287/250000 : ℝ))^9/362880 + (-(1/20) * (173287/250000 : ℝ))^10/3628800 + (-(1/20) * (173287/250000 : ℝ))^11/39916800) = (1882670198958311661712478026980161136281865823950043433819578815564816128926995337/1949062500000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (693147/1000000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (693147/1000000 : ℝ)) + (-(1/20) * (693147/1000000 : ℝ))^2/2 + (-(1/20) * (693147/1000000 : ℝ))^3/6 + (-(1/20) * (693147/1000000 : ℝ))^4/24 + (-(1/20) * (693147/1000000 : ℝ))^5/120 + (-(1/20) * (693147/1000000 : ℝ))^6/720 + (-(1/20) * (693147/1000000 : ℝ))^7/5040 + (-(1/20) * (693147/1000000 : ℝ))^8/40320 + (-(1/20) * (693147/1000000 : ℝ))^9/362880 + (-(1/20) * (693147/1000000 : ℝ))^10/3628800 + (-(1/20) * (693147/1000000 : ℝ))^11/39916800) = (13926792841263156287766335911160264916030708234157181502684143171345886932629036995691/14417920000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (9659361/10000000 : ℝ) ≤ (1882670198958311661712478026980161136281865823950043433819578815564816128926995337/1949062500000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (13926792841263156287766335911160264916030708234157181502684143171345886932629036995691/14417920000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (1931873/2000000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_3 : (4732753/5000000 : ℝ) ≤ (3:ℝ)^(-(1/20 : ℝ)) ∧ (3:ℝ)^(-(1/20 : ℝ)) ≤ (946551/1000000 : ℝ) := by
  have hp : (0:ℝ) < 3 := by norm_num
  have hl := log_bounds_3
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 3)]
  have h1 : Real.exp (-(1/20) * (1098613/1000000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 3) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 3) ≤ Real.exp (-(1/20) * (274653/250000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (1098613/1000000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (1098613/1000000 : ℝ)) + (-(1/20) * (1098613/1000000 : ℝ))^2/2 + (-(1/20) * (1098613/1000000 : ℝ))^3/6 + (-(1/20) * (1098613/1000000 : ℝ))^4/24 + (-(1/20) * (1098613/1000000 : ℝ))^5/120 + (-(1/20) * (1098613/1000000 : ℝ))^6/720 + (-(1/20) * (1098613/1000000 : ℝ))^7/5040 + (-(1/20) * (1098613/1000000 : ℝ))^8/40320 + (-(1/20) * (1098613/1000000 : ℝ))^9/362880 + (-(1/20) * (1098613/1000000 : ℝ))^10/3628800 + (-(1/20) * (1098613/1000000 : ℝ))^11/39916800) = (7738015443628060140399003641990802850158956828834355738025703908185148327104611771780563/8174960640000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (274653/250000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (274653/250000 : ℝ)) + (-(1/20) * (274653/250000 : ℝ))^2/2 + (-(1/20) * (274653/250000 : ℝ))^3/6 + (-(1/20) * (274653/250000 : ℝ))^4/24 + (-(1/20) * (274653/250000 : ℝ))^5/120 + (-(1/20) * (274653/250000 : ℝ))^6/720 + (-(1/20) * (274653/250000 : ℝ))^7/5040 + (-(1/20) * (274653/250000 : ℝ))^8/40320 + (-(1/20) * (274653/250000 : ℝ))^9/362880 + (-(1/20) * (274653/250000 : ℝ))^10/3628800 + (-(1/20) * (274653/250000 : ℝ))^11/39916800) = (22776379498519550118391827023511875019062650761919498283871425176700241042241963/24062500000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (4732753/5000000 : ℝ) ≤ (7738015443628060140399003641990802850158956828834355738025703908185148327104611771780563/8174960640000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (22776379498519550118391827023511875019062650761919498283871425176700241042241963/24062500000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (946551/1000000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_4 : (1166291/1250000 : ℝ) ≤ (4:ℝ)^(-(1/20 : ℝ)) ∧ (4:ℝ)^(-(1/20 : ℝ)) ≤ (2332583/2500000 : ℝ) := by
  have hp : (0:ℝ) < 4 := by norm_num
  have hl := log_bounds_4
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 4)]
  have h1 : Real.exp (-(1/20) * (277259/200000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 4) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 4) ≤ Real.exp (-(1/20) * (693147/500000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (277259/200000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (277259/200000 : ℝ)) + (-(1/20) * (277259/200000 : ℝ))^2/2 + (-(1/20) * (277259/200000 : ℝ))^3/6 + (-(1/20) * (277259/200000 : ℝ))^4/24 + (-(1/20) * (277259/200000 : ℝ))^5/120 + (-(1/20) * (277259/200000 : ℝ))^6/720 + (-(1/20) * (277259/200000 : ℝ))^7/5040 + (-(1/20) * (277259/200000 : ℝ))^8/40320 + (-(1/20) * (277259/200000 : ℝ))^9/362880 + (-(1/20) * (277259/200000 : ℝ))^10/3628800 + (-(1/20) * (277259/200000 : ℝ))^11/39916800) = (156211358473865235413131196657879862439831532494165051917651694022686326489428141/167423193907200000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (693147/500000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (693147/500000 : ℝ)) + (-(1/20) * (693147/500000 : ℝ))^2/2 + (-(1/20) * (693147/500000 : ℝ))^3/6 + (-(1/20) * (693147/500000 : ℝ))^4/24 + (-(1/20) * (693147/500000 : ℝ))^5/120 + (-(1/20) * (693147/500000 : ℝ))^6/720 + (-(1/20) * (693147/500000 : ℝ))^7/5040 + (-(1/20) * (693147/500000 : ℝ))^8/40320 + (-(1/20) * (693147/500000 : ℝ))^9/362880 + (-(1/20) * (693147/500000 : ℝ))^10/3628800 + (-(1/20) * (693147/500000 : ℝ))^11/39916800) = (6568552379020868969577301288052233160886191559497401772493026040649457991866995691/7040000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (1166291/1250000 : ℝ) ≤ (156211358473865235413131196657879862439831532494165051917651694022686326489428141/167423193907200000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (6568552379020868969577301288052233160886191559497401772493026040649457991866995691/7040000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (2332583/2500000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_5 : (9226807/10000000 : ℝ) ≤ (5:ℝ)^(-(1/20 : ℝ)) ∧ (5:ℝ)^(-(1/20 : ℝ)) ≤ (922681/1000000 : ℝ) := by
  have hp : (0:ℝ) < 5 := by norm_num
  have hl := log_bounds_5
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 5)]
  have h1 : Real.exp (-(1/20) * (804719/500000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 5) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 5) ≤ Real.exp (-(1/20) * (1609437/1000000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (804719/500000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (804719/500000 : ℝ)) + (-(1/20) * (804719/500000 : ℝ))^2/2 + (-(1/20) * (804719/500000 : ℝ))^3/6 + (-(1/20) * (804719/500000 : ℝ))^4/24 + (-(1/20) * (804719/500000 : ℝ))^5/120 + (-(1/20) * (804719/500000 : ℝ))^6/720 + (-(1/20) * (804719/500000 : ℝ))^7/5040 + (-(1/20) * (804719/500000 : ℝ))^8/40320 + (-(1/20) * (804719/500000 : ℝ))^9/362880 + (-(1/20) * (804719/500000 : ℝ))^10/3628800 + (-(1/20) * (804719/500000 : ℝ))^11/39916800) = (3683046617693095027220668092429727404670325703520565730067847277960533627718082940081/3991680000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (1609437/1000000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (1609437/1000000 : ℝ)) + (-(1/20) * (1609437/1000000 : ℝ))^2/2 + (-(1/20) * (1609437/1000000 : ℝ))^3/6 + (-(1/20) * (1609437/1000000 : ℝ))^4/24 + (-(1/20) * (1609437/1000000 : ℝ))^5/120 + (-(1/20) * (1609437/1000000 : ℝ))^6/720 + (-(1/20) * (1609437/1000000 : ℝ))^7/5040 + (-(1/20) * (1609437/1000000 : ℝ))^8/40320 + (-(1/20) * (1609437/1000000 : ℝ))^9/362880 + (-(1/20) * (1609437/1000000 : ℝ))^10/3628800 + (-(1/20) * (1609437/1000000 : ℝ))^11/39916800) = (93121973459005453038522931947210182811784418556070022890046526276781631011828855406827/100925440000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (9226807/10000000 : ℝ) ≤ (3683046617693095027220668092429727404670325703520565730067847277960533627718082940081/3991680000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (93121973459005453038522931947210182811784418556070022890046526276781631011828855406827/100925440000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (922681/1000000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_6 : (9143077/10000000 : ℝ) ≤ (6:ℝ)^(-(1/20 : ℝ)) ∧ (6:ℝ)^(-(1/20 : ℝ)) ≤ (228577/250000 : ℝ) := by
  have hp : (0:ℝ) < 6 := by norm_num
  have hl := log_bounds_6
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 6)]
  have h1 : Real.exp (-(1/20) * (22397/12500 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 6) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 6) ≤ Real.exp (-(1/20) * (1791759/1000000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (22397/12500 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (22397/12500 : ℝ)) + (-(1/20) * (22397/12500 : ℝ))^2/2 + (-(1/20) * (22397/12500 : ℝ))^3/6 + (-(1/20) * (22397/12500 : ℝ))^4/24 + (-(1/20) * (22397/12500 : ℝ))^5/120 + (-(1/20) * (22397/12500 : ℝ))^6/720 + (-(1/20) * (22397/12500 : ℝ))^7/5040 + (-(1/20) * (22397/12500 : ℝ))^8/40320 + (-(1/20) * (22397/12500 : ℝ))^9/362880 + (-(1/20) * (22397/12500 : ℝ))^10/3628800 + (-(1/20) * (22397/12500 : ℝ))^11/39916800) = (8701382086450448906911126336687044533022450740242049628366089653547/9516906738281250000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (1791759/1000000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (1791759/1000000 : ℝ)) + (-(1/20) * (1791759/1000000 : ℝ))^2/2 + (-(1/20) * (1791759/1000000 : ℝ))^3/6 + (-(1/20) * (1791759/1000000 : ℝ))^4/24 + (-(1/20) * (1791759/1000000 : ℝ))^5/120 + (-(1/20) * (1791759/1000000 : ℝ))^6/720 + (-(1/20) * (1791759/1000000 : ℝ))^7/5040 + (-(1/20) * (1791759/1000000 : ℝ))^8/40320 + (-(1/20) * (1791759/1000000 : ℝ))^9/362880 + (-(1/20) * (1791759/1000000 : ℝ))^10/3628800 + (-(1/20) * (1791759/1000000 : ℝ))^11/39916800) = (92276921876327269284292636666968143317729608349338045399088852917286925982533521397761/100925440000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (9143077/10000000 : ℝ) ≤ (8701382086450448906911126336687044533022450740242049628366089653547/9516906738281250000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (92276921876327269284292636666968143317729608349338045399088852917286925982533521397761/100925440000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (228577/250000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_7 : (9072877/10000000 : ℝ) ≤ (7:ℝ)^(-(1/20 : ℝ)) ∧ (7:ℝ)^(-(1/20 : ℝ)) ≤ (113411/125000 : ℝ) := by
  have hp : (0:ℝ) < 7 := by norm_num
  have hl := log_bounds_7
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 7)]
  have h1 : Real.exp (-(1/20) * (1945911/1000000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 7) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 7) ≤ Real.exp (-(1/20) * (194591/100000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (1945911/1000000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (1945911/1000000 : ℝ)) + (-(1/20) * (1945911/1000000 : ℝ))^2/2 + (-(1/20) * (1945911/1000000 : ℝ))^3/6 + (-(1/20) * (1945911/1000000 : ℝ))^4/24 + (-(1/20) * (1945911/1000000 : ℝ))^5/120 + (-(1/20) * (1945911/1000000 : ℝ))^6/720 + (-(1/20) * (1945911/1000000 : ℝ))^7/5040 + (-(1/20) * (1945911/1000000 : ℝ))^8/40320 + (-(1/20) * (1945911/1000000 : ℝ))^9/362880 + (-(1/20) * (1945911/1000000 : ℝ))^10/3628800 + (-(1/20) * (1945911/1000000 : ℝ))^11/39916800) = (1189200288270482478808674091926520880963929959397506980665887295895539812744667703597/1310720000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (194591/100000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (194591/100000 : ℝ)) + (-(1/20) * (194591/100000 : ℝ))^2/2 + (-(1/20) * (194591/100000 : ℝ))^3/6 + (-(1/20) * (194591/100000 : ℝ))^4/24 + (-(1/20) * (194591/100000 : ℝ))^5/120 + (-(1/20) * (194591/100000 : ℝ))^6/720 + (-(1/20) * (194591/100000 : ℝ))^7/5040 + (-(1/20) * (194591/100000 : ℝ))^8/40320 + (-(1/20) * (194591/100000 : ℝ))^9/362880 + (-(1/20) * (194591/100000 : ℝ))^10/3628800 + (-(1/20) * (194591/100000 : ℝ))^11/39916800) = (74170425687951183887825633540334760824796445691171496196220572746113332479009/81749606400000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (9072877/10000000 : ℝ) ≤ (1189200288270482478808674091926520880963929959397506980665887295895539812744667703597/1310720000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (74170425687951183887825633540334760824796445691171496196220572746113332479009/81749606400000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (113411/125000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_8 : (9012503/10000000 : ℝ) ≤ (8:ℝ)^(-(1/20 : ℝ)) ∧ (8:ℝ)^(-(1/20 : ℝ)) ≤ (4506253/5000000 : ℝ) := by
  have hp : (0:ℝ) < 8 := by norm_num
  have hl := log_bounds_8
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 8)]
  have h1 : Real.exp (-(1/20) * (1039721/500000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 8) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 8) ≤ Real.exp (-(1/20) * (2079441/1000000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (1039721/500000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (1039721/500000 : ℝ)) + (-(1/20) * (1039721/500000 : ℝ))^2/2 + (-(1/20) * (1039721/500000 : ℝ))^3/6 + (-(1/20) * (1039721/500000 : ℝ))^4/24 + (-(1/20) * (1039721/500000 : ℝ))^5/120 + (-(1/20) * (1039721/500000 : ℝ))^6/720 + (-(1/20) * (1039721/500000 : ℝ))^7/5040 + (-(1/20) * (1039721/500000 : ℝ))^8/40320 + (-(1/20) * (1039721/500000 : ℝ))^9/362880 + (-(1/20) * (1039721/500000 : ℝ))^10/3628800 + (-(1/20) * (1039721/500000 : ℝ))^11/39916800) = (3597503364153981316196677700387968112233947319028022926272846640955768463780817131079/3991680000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (2079441/1000000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (2079441/1000000 : ℝ)) + (-(1/20) * (2079441/1000000 : ℝ))^2/2 + (-(1/20) * (2079441/1000000 : ℝ))^3/6 + (-(1/20) * (2079441/1000000 : ℝ))^4/24 + (-(1/20) * (2079441/1000000 : ℝ))^5/120 + (-(1/20) * (2079441/1000000 : ℝ))^6/720 + (-(1/20) * (2079441/1000000 : ℝ))^7/5040 + (-(1/20) * (2079441/1000000 : ℝ))^8/40320 + (-(1/20) * (2079441/1000000 : ℝ))^9/362880 + (-(1/20) * (2079441/1000000 : ℝ))^10/3628800 + (-(1/20) * (2079441/1000000 : ℝ))^11/39916800) = (12994157421819589831652995756226509898783541460371625509312886250856243035011355673577/14417920000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (9012503/10000000 : ℝ) ≤ (3597503364153981316196677700387968112233947319028022926272846640955768463780817131079/3991680000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (12994157421819589831652995756226509898783541460371625509312886250856243035011355673577/14417920000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (4506253/5000000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_9 : (8959583/10000000 : ℝ) ≤ (9:ℝ)^(-(1/20 : ℝ)) ∧ (9:ℝ)^(-(1/20 : ℝ)) ≤ (4479793/5000000 : ℝ) := by
  have hp : (0:ℝ) < 9 := by norm_num
  have hl := log_bounds_9
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 9)]
  have h1 : Real.exp (-(1/20) * (87889/40000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 9) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 9) ≤ Real.exp (-(1/20) * (274653/125000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (87889/40000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (87889/40000 : ℝ)) + (-(1/20) * (87889/40000 : ℝ))^2/2 + (-(1/20) * (87889/40000 : ℝ))^3/6 + (-(1/20) * (87889/40000 : ℝ))^4/24 + (-(1/20) * (87889/40000 : ℝ))^5/120 + (-(1/20) * (87889/40000 : ℝ))^6/720 + (-(1/20) * (87889/40000 : ℝ))^7/5040 + (-(1/20) * (87889/40000 : ℝ))^8/40320 + (-(1/20) * (87889/40000 : ℝ))^9/362880 + (-(1/20) * (87889/40000 : ℝ))^10/3628800 + (-(1/20) * (87889/40000 : ℝ))^11/39916800) = (438869500444228879396931201948299691762272785944291123911226080368687673/489832430174208000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (274653/125000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (274653/125000 : ℝ)) + (-(1/20) * (274653/125000 : ℝ))^2/2 + (-(1/20) * (274653/125000 : ℝ))^3/6 + (-(1/20) * (274653/125000 : ℝ))^4/24 + (-(1/20) * (274653/125000 : ℝ))^5/120 + (-(1/20) * (274653/125000 : ℝ))^6/720 + (-(1/20) * (274653/125000 : ℝ))^7/5040 + (-(1/20) * (274653/125000 : ℝ))^8/40320 + (-(1/20) * (274653/125000 : ℝ))^9/362880 + (-(1/20) * (274653/125000 : ℝ))^10/3628800 + (-(1/20) * (274653/125000 : ℝ))^11/39916800) = (10526855987430634604910968896118541593068431905346183712113774230140994741963/11749267578125000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (8959583/10000000 : ℝ) ≤ (438869500444228879396931201948299691762272785944291123911226080368687673/489832430174208000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (10526855987430634604910968896118541593068431905346183712113774230140994741963/11749267578125000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (4479793/5000000 : ℝ) := by norm_num
    linarith

private lemma q_bounds_10 : (8912507/10000000 : ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) ∧ (10:ℝ)^(-(1/20 : ℝ)) ≤ (8912511/10000000 : ℝ) := by
  have hp : (0:ℝ) < 10 := by norm_num
  have hl := log_bounds_10
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log 10)]
  have h1 : Real.exp (-(1/20) * (1151293/500000 : ℝ)) ≤ Real.exp (-(1/20) * Real.log 10) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have h2 : Real.exp (-(1/20) * Real.log 10) ≤ Real.exp (-(1/20) * (460517/200000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hl.1, hl.2]
  have e1 := exp12 (-(1/20) * (1151293/500000 : ℝ)) (by norm_num)
  have px1 : (1 + (-(1/20) * (1151293/500000 : ℝ)) + (-(1/20) * (1151293/500000 : ℝ))^2/2 + (-(1/20) * (1151293/500000 : ℝ))^3/6 + (-(1/20) * (1151293/500000 : ℝ))^4/24 + (-(1/20) * (1151293/500000 : ℝ))^5/120 + (-(1/20) * (1151293/500000 : ℝ))^6/720 + (-(1/20) * (1151293/500000 : ℝ))^7/5040 + (-(1/20) * (1151293/500000 : ℝ))^8/40320 + (-(1/20) * (1151293/500000 : ℝ))^9/362880 + (-(1/20) * (1151293/500000 : ℝ))^10/3628800 + (-(1/20) * (1151293/500000 : ℝ))^11/39916800) = (323417125762910305591449797160250502655436587065009331889476113994147085397226096913/362880000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px1] at e1
  clear px1
  have e2 := exp12 (-(1/20) * (460517/200000 : ℝ)) (by norm_num)
  have px2 : (1 + (-(1/20) * (460517/200000 : ℝ)) + (-(1/20) * (460517/200000 : ℝ))^2/2 + (-(1/20) * (460517/200000 : ℝ))^3/6 + (-(1/20) * (460517/200000 : ℝ))^4/24 + (-(1/20) * (460517/200000 : ℝ))^5/120 + (-(1/20) * (460517/200000 : ℝ))^6/720 + (-(1/20) * (460517/200000 : ℝ))^7/5040 + (-(1/20) * (460517/200000 : ℝ))^8/40320 + (-(1/20) * (460517/200000 : ℝ))^9/362880 + (-(1/20) * (460517/200000 : ℝ))^10/3628800 + (-(1/20) * (460517/200000 : ℝ))^11/39916800) = (149216079328950332029598986341540586802370594339708364724899704961851352576532867/167423193907200000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px2] at e2
  clear px2
  constructor
  · have hge := abs_le.mp e1 |>.1
    have hP : (8912507/10000000 : ℝ) ≤ (323417125762910305591449797160250502655436587065009331889476113994147085397226096913/362880000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 1/100000000 := by norm_num
    linarith
  · have hle := abs_le.mp e2 |>.2
    have hP : (149216079328950332029598986341540586802370594339708364724899704961851352576532867/167423193907200000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + 1/100000000 ≤ (8912511/10000000 : ℝ) := by norm_num
    linarith

/-! ### Bounds on `cos` and `sin` of `(3/2) log n` -/

private lemma cos_bounds_2 : |Real.cos ((3/2) * Real.log 2) - (506479/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_2
  have hd : |(3/2) * Real.log 2 - (10397/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 2) - Real.cos (10397/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (10397/10000 : ℝ) (by norm_num)
  have px : (1 - (10397/10000 : ℝ)^2/2 + (10397/10000 : ℝ)^4/24 - (10397/10000 : ℝ)^6/720 + (10397/10000 : ℝ)^8/40320 - (10397/10000 : ℝ)^10/3628800 + (10397/10000 : ℝ)^12/479001600 - (10397/10000 : ℝ)^14/87178291200 + (10397/10000 : ℝ)^16/20922789888000) = (15138503961662549258165377181483654110746025026138455753232640949362758531703/29889699840000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(15138503961662549258165377181483654110746025026138455753232640949362758531703/29889699840000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (506479/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_2 : |Real.sin ((3/2) * Real.log 2) - (215563/250000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_2
  have hd : |(3/2) * Real.log 2 - (10397/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 2) - Real.sin (10397/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (10397/10000 : ℝ) (by norm_num)
  have px : ((10397/10000 : ℝ) - (10397/10000 : ℝ)^3/6 + (10397/10000 : ℝ)^5/120 - (10397/10000 : ℝ)^7/5040 + (10397/10000 : ℝ)^9/362880 - (10397/10000 : ℝ)^11/39916800 + (10397/10000 : ℝ)^13/6227020800 - (10397/10000 : ℝ)^15/1307674368000) = (1127545260698973747851498018516703838304550246041793805113672060397584907/1307674368000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(1127545260698973747851498018516703838304550246041793805113672060397584907/1307674368000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (215563/250000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_3 : |Real.cos ((3/2) * Real.log 3) - (-77027/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_3
  have hd : |(3/2) * Real.log 3 - (16479/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 3) - Real.cos (16479/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (16479/10000 : ℝ) (by norm_num)
  have px : (1 - (16479/10000 : ℝ)^2/2 + (16479/10000 : ℝ)^4/24 - (16479/10000 : ℝ)^6/720 + (16479/10000 : ℝ)^8/40320 - (16479/10000 : ℝ)^10/3628800 + (16479/10000 : ℝ)^12/479001600 - (16479/10000 : ℝ)^14/87178291200 + (16479/10000 : ℝ)^16/20922789888000) = (-22107352529123871787603872460791043819751423815516934828513810052095846551/287006720000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-22107352529123871787603872460791043819751423815516934828513810052095846551/287006720000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (-77027/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_3 : |Real.sin ((3/2) * Real.log 3) - (997029/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_3
  have hd : |(3/2) * Real.log 3 - (16479/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 3) - Real.sin (16479/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (16479/10000 : ℝ) (by norm_num)
  have px : ((16479/10000 : ℝ) - (16479/10000 : ℝ)^3/6 + (16479/10000 : ℝ)^5/120 - (16479/10000 : ℝ)^7/5040 + (16479/10000 : ℝ)^9/362880 - (16479/10000 : ℝ)^11/39916800 + (16479/10000 : ℝ)^13/6227020800 - (16479/10000 : ℝ)^15/1307674368000) = (1788462615443329413435014016303365782751457360164797919992002559930569/1793792000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(1788462615443329413435014016303365782751457360164797919992002559930569/1793792000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (997029/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_4 : |Real.cos ((3/2) * Real.log 4) - (-243479/500000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_4
  have hd : |(3/2) * Real.log 4 - (10397/5000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 4) - Real.cos (10397/5000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (10397/5000 : ℝ) (by norm_num)
  have px : (1 - (10397/5000 : ℝ)^2/2 + (10397/5000 : ℝ)^4/24 - (10397/5000 : ℝ)^6/720 + (10397/5000 : ℝ)^8/40320 - (10397/5000 : ℝ)^10/3628800 + (10397/5000 : ℝ)^12/479001600 - (10397/5000 : ℝ)^14/87178291200 + (10397/5000 : ℝ)^16/20922789888000) = (-1554645193118421527177441324444145559081548647188764609823699418690278079/3192564375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-1554645193118421527177441324444145559081548647188764609823699418690278079/3192564375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (-243479/500000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_4 : |Real.sin ((3/2) * Real.log 4) - (34937/40000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_4
  have hd : |(3/2) * Real.log 4 - (10397/5000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 4) - Real.sin (10397/5000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (10397/5000 : ℝ) (by norm_num)
  have px : ((10397/5000 : ℝ) - (10397/5000 : ℝ)^3/6 + (10397/5000 : ℝ)^5/120 - (10397/5000 : ℝ)^7/5040 + (10397/5000 : ℝ)^9/362880 - (10397/5000 : ℝ)^11/39916800 + (10397/5000 : ℝ)^13/6227020800 - (10397/5000 : ℝ)^15/1307674368000) = (3168711967892528365286040186452502021971388735348934694295240689537/3627914062500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(3168711967892528365286040186452502021971388735348934694295240689537/3627914062500000000000000000000000000000000000000000000000000000000 : ℝ) - (34937/40000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_5 : |Real.cos ((3/2) * Real.log 5) - (-186711/250000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_5
  have hd : |(3/2) * Real.log 5 - (24141/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 5) - Real.cos (24141/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (24141/10000 : ℝ) (by norm_num)
  have px : (1 - (24141/10000 : ℝ)^2/2 + (24141/10000 : ℝ)^4/24 - (24141/10000 : ℝ)^6/720 + (24141/10000 : ℝ)^8/40320 - (24141/10000 : ℝ)^10/3628800 + (24141/10000 : ℝ)^12/479001600 - (24141/10000 : ℝ)^14/87178291200 + (24141/10000 : ℝ)^16/20922789888000) = (-2355486639153621223804944318328240607332552959377142341398678078346649781/3153920000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-2355486639153621223804944318328240607332552959377142341398678078346649781/3153920000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (-186711/250000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_5 : |Real.sin ((3/2) * Real.log 5) - (664999/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_5
  have hd : |(3/2) * Real.log 5 - (24141/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 5) - Real.sin (24141/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (24141/10000 : ℝ) (by norm_num)
  have px : ((24141/10000 : ℝ) - (24141/10000 : ℝ)^3/6 + (24141/10000 : ℝ)^5/120 - (24141/10000 : ℝ)^7/5040 + (24141/10000 : ℝ)^9/362880 - (24141/10000 : ℝ)^11/39916800 + (24141/10000 : ℝ)^13/6227020800 - (24141/10000 : ℝ)^15/1307674368000) = (8341748979927051499179559457111690278633868693933425406510969529117/12544000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(8341748979927051499179559457111690278633868693933425406510969529117/12544000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (664999/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_6 : |Real.cos ((3/2) * Real.log 6) - (-898703/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_6
  have hd : |(3/2) * Real.log 6 - (6719/2500 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 6) - Real.cos (6719/2500 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (6719/2500 : ℝ) (by norm_num)
  have px : (1 - (6719/2500 : ℝ)^2/2 + (6719/2500 : ℝ)^4/24 - (6719/2500 : ℝ)^6/720 + (6719/2500 : ℝ)^8/40320 - (6719/2500 : ℝ)^10/3628800 + (6719/2500 : ℝ)^12/479001600 - (6719/2500 : ℝ)^14/87178291200 + (6719/2500 : ℝ)^16/20922789888000) = (-43780029226489895956696796829412546897387436886156275413000978379519/48714666366577148437500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-43780029226489895956696796829412546897387436886156275413000978379519/48714666366577148437500000000000000000000000000000000000000000000000 : ℝ) - (-898703/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_6 : |Real.sin ((3/2) * Real.log 6) - (438557/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_6
  have hd : |(3/2) * Real.log 6 - (6719/2500 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 6) - Real.sin (6719/2500 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (6719/2500 : ℝ) (by norm_num)
  have px : ((6719/2500 : ℝ) - (6719/2500 : ℝ)^3/6 + (6719/2500 : ℝ)^5/120 - (6719/2500 : ℝ)^7/5040 + (6719/2500 : ℝ)^9/362880 - (6719/2500 : ℝ)^11/39916800 + (6719/2500 : ℝ)^13/6227020800 - (6719/2500 : ℝ)^15/1307674368000) = (534104162952414768525534558871840445550756133711466107149991201/1217866659164428710937500000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(534104162952414768525534558871840445550756133711466107149991201/1217866659164428710937500000000000000000000000000000000000000000 : ℝ) - (438557/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_7 : |Real.cos ((3/2) * Real.log 7) - (-243821/250000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_7
  have hd : |(3/2) * Real.log 7 - (7297/2500 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 7) - Real.cos (7297/2500 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (7297/2500 : ℝ) (by norm_num)
  have px : (1 - (7297/2500 : ℝ)^2/2 + (7297/2500 : ℝ)^4/24 - (7297/2500 : ℝ)^6/720 + (7297/2500 : ℝ)^8/40320 - (7297/2500 : ℝ)^10/3628800 + (7297/2500 : ℝ)^12/479001600 - (7297/2500 : ℝ)^14/87178291200 + (7297/2500 : ℝ)^16/20922789888000) = (-6787234699393548153464420090498919463158000656300864892787458298697/6959238052368164062500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-6787234699393548153464420090498919463158000656300864892787458298697/6959238052368164062500000000000000000000000000000000000000000000000 : ℝ) - (-243821/250000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_7 : |Real.sin ((3/2) * Real.log 7) - (110477/500000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_7
  have hd : |(3/2) * Real.log 7 - (7297/2500 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 7) - Real.sin (7297/2500 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (7297/2500 : ℝ) (by norm_num)
  have px : ((7297/2500 : ℝ) - (7297/2500 : ℝ)^3/6 + (7297/2500 : ℝ)^5/120 - (7297/2500 : ℝ)^7/5040 + (7297/2500 : ℝ)^9/362880 - (7297/2500 : ℝ)^11/39916800 + (7297/2500 : ℝ)^13/6227020800 - (7297/2500 : ℝ)^15/1307674368000) = (269092375739519562877308955674783178783542765501890272587093407/1217866659164428710937500000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(269092375739519562877308955674783178783542765501890272587093407/1217866659164428710937500000000000000000000000000000000000000000 : ℝ) - (110477/500000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_8 : |Real.cos ((3/2) * Real.log 8) - (-999747/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_8
  have hd : |(3/2) * Real.log 8 - (31191/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 8) - Real.cos (31191/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (31191/10000 : ℝ) (by norm_num)
  have px : (1 - (31191/10000 : ℝ)^2/2 + (31191/10000 : ℝ)^4/24 - (31191/10000 : ℝ)^6/720 + (31191/10000 : ℝ)^8/40320 - (31191/10000 : ℝ)^10/3628800 + (31191/10000 : ℝ)^12/479001600 - (31191/10000 : ℝ)^14/87178291200 + (31191/10000 : ℝ)^16/20922789888000) = (-286934087794334309489425594997900074723012097087944873651249089972230286871/287006720000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-286934087794334309489425594997900074723012097087944873651249089972230286871/287006720000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (-999747/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_8 : |Real.sin ((3/2) * Real.log 8) - (2249/100000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_8
  have hd : |(3/2) * Real.log 8 - (31191/10000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 8) - Real.sin (31191/10000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (31191/10000 : ℝ) (by norm_num)
  have px : ((31191/10000 : ℝ) - (31191/10000 : ℝ)^3/6 + (31191/10000 : ℝ)^5/120 - (31191/10000 : ℝ)^7/5040 + (31191/10000 : ℝ)^9/362880 - (31191/10000 : ℝ)^11/39916800 + (31191/10000 : ℝ)^13/6227020800 - (31191/10000 : ℝ)^15/1307674368000) = (40342512768670518413961948022104562191998458676990699052973663724481/1793792000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(40342512768670518413961948022104562191998458676990699052973663724481/1793792000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (2249/100000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_9 : |Real.cos ((3/2) * Real.log 9) - (-988133/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_9
  have hd : |(3/2) * Real.log 9 - (16479/5000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 9) - Real.cos (16479/5000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (16479/5000 : ℝ) (by norm_num)
  have px : (1 - (16479/5000 : ℝ)^2/2 + (16479/5000 : ℝ)^4/24 - (16479/5000 : ℝ)^6/720 + (16479/5000 : ℝ)^8/40320 - (16479/5000 : ℝ)^10/3628800 + (16479/5000 : ℝ)^12/479001600 - (16479/5000 : ℝ)^14/87178291200 + (16479/5000 : ℝ)^16/20922789888000) = (-88314411067308443768899314477064461290817545612112722861445920323399/89375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-88314411067308443768899314477064461290817545612112722861445920323399/89375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (-988133/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_9 : |Real.sin ((3/2) * Real.log 9) - (-153599/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_9
  have hd : |(3/2) * Real.log 9 - (16479/5000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 9) - Real.sin (16479/5000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (16479/5000 : ℝ) (by norm_num)
  have px : ((16479/5000 : ℝ) - (16479/5000 : ℝ)^3/6 + (16479/5000 : ℝ)^5/120 - (16479/5000 : ℝ)^7/5040 + (16479/5000 : ℝ)^9/362880 - (16479/5000 : ℝ)^11/39916800 + (16479/5000 : ℝ)^13/6227020800 - (16479/5000 : ℝ)^15/1307674368000) = (-8408325563070740470761944026370358871973659472304696655690069431/54742187500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-8408325563070740470761944026370358871973659472304696655690069431/54742187500000000000000000000000000000000000000000000000000000000 : ℝ) - (-153599/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma cos_bounds_10 : |Real.cos ((3/2) * Real.log 10) - (-951657/1000000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_10
  have hd : |(3/2) * Real.log 10 - (17269/5000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.cos ((3/2) * Real.log 10) - Real.cos (17269/5000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have h2 := cos_taylor_real (17269/5000 : ℝ) (by norm_num)
  have px : (1 - (17269/5000 : ℝ)^2/2 + (17269/5000 : ℝ)^4/24 - (17269/5000 : ℝ)^6/720 + (17269/5000 : ℝ)^8/40320 - (17269/5000 : ℝ)^10/3628800 + (17269/5000 : ℝ)^12/479001600 - (17269/5000 : ℝ)^14/87178291200 + (17269/5000 : ℝ)^16/20922789888000) = (-62004626158264430543534541842287410530476275663458181162406968526853231/65154375000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-62004626158264430543534541842287410530476275663458181162406968526853231/65154375000000000000000000000000000000000000000000000000000000000000000 : ℝ) - (-951657/1000000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

private lemma sin_bounds_10 : |Real.sin ((3/2) * Real.log 10) - (-76791/250000 : ℝ)| ≤ 1/1000 := by
  have hl := log_bounds_10
  have hd : |(3/2) * Real.log 10 - (17269/5000 : ℝ)| ≤ 1/9000 := by
    rw [abs_le]; constructor <;> nlinarith [hl.1, hl.2]
  have h1 : |Real.sin ((3/2) * Real.log 10) - Real.sin (17269/5000 : ℝ)| ≤ 1/9000 :=
    (Real.abs_sin_sub_sin_le _ _).trans hd
  have h2 := sin_taylor_real (17269/5000 : ℝ) (by norm_num)
  have px : ((17269/5000 : ℝ) - (17269/5000 : ℝ)^3/6 + (17269/5000 : ℝ)^5/120 - (17269/5000 : ℝ)^7/5040 + (17269/5000 : ℝ)^9/362880 - (17269/5000 : ℝ)^11/39916800 + (17269/5000 : ℝ)^13/6227020800 - (17269/5000 : ℝ)^15/1307674368000) = (-250163372672421430933669069360309146555769735857471447081636355501/814429687500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [px] at h2
  clear px
  have h3 : |(-250163372672421430933669069360309146555769735857471447081636355501/814429687500000000000000000000000000000000000000000000000000000000 : ℝ) - (-76791/250000 : ℝ)| ≤ 1/1000000 := by norm_num
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  have cc := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

/-! ### The exponent step and `p` bounds -/

/-- `x^{-(1+k/20)} = x⁻¹ (x^{-1/20})^k` for `x > 0`. -/
private lemma rpow_step (x : ℝ) (hx : 0 < x) (k : ℕ) :
    x^(-(1 + (k:ℝ)/20)) = x^(-1 : ℝ) * (x^(-(1/20 : ℝ)))^k := by
  rw [show (-(1 + (k:ℝ)/20) : ℝ) = -1 + (-(1/20)) * (k:ℝ) by ring]
  rw [Real.rpow_add hx, Real.rpow_mul (le_of_lt hx), Real.rpow_natCast]

private lemma p_bounds_2_0 : (1/2 : ℝ) ≤ (2:ℝ)^(-(1 : ℝ)) ∧
    (2:ℝ)^(-(1 : ℝ)) ≤ (1/2 : ℝ) := by
  have hq := q_bounds_2
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (2:ℝ) (by norm_num) 0]
  have hinv : (2:ℝ)^(-1 : ℝ) = 1/2 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (1/2 : ℝ) ≤ 1/2 * ((9659361/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/2 * ((9659361/10000000 : ℝ))^0 ≤ 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/2 * ((1931873/2000000 : ℝ))^0 ≤ (1/2 : ℝ) := by norm_num
    have hmono : 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/2 * ((1931873/2000000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (2:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_2_1 : (60371/125000 : ℝ) ≤ (2:ℝ)^(-(21/20 : ℝ)) ∧
    (2:ℝ)^(-(21/20 : ℝ)) ≤ (482969/1000000 : ℝ) := by
  have hq := q_bounds_2
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (2:ℝ) (by norm_num) 1]
  have hinv : (2:ℝ)^(-1 : ℝ) = 1/2 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (60371/125000 : ℝ) ≤ 1/2 * ((9659361/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/2 * ((9659361/10000000 : ℝ))^1 ≤ 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/2 * ((1931873/2000000 : ℝ))^1 ≤ (482969/1000000 : ℝ) := by norm_num
    have hmono : 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/2 * ((1931873/2000000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (2:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_2_2 : (116629/250000 : ℝ) ≤ (2:ℝ)^(-(11/10 : ℝ)) ∧
    (2:ℝ)^(-(11/10 : ℝ)) ≤ (466517/1000000 : ℝ) := by
  have hq := q_bounds_2
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (2:ℝ) (by norm_num) 2]
  have hinv : (2:ℝ)^(-1 : ℝ) = 1/2 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (116629/250000 : ℝ) ≤ 1/2 * ((9659361/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/2 * ((9659361/10000000 : ℝ))^2 ≤ 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/2 * ((1931873/2000000 : ℝ))^2 ≤ (466517/1000000 : ℝ) := by norm_num
    have hmono : 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/2 * ((1931873/2000000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (2:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_2_3 : (7041/15625 : ℝ) ≤ (2:ℝ)^(-(23/20 : ℝ)) ∧
    (2:ℝ)^(-(23/20 : ℝ)) ≤ (225313/500000 : ℝ) := by
  have hq := q_bounds_2
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (2:ℝ) (by norm_num) 3]
  have hinv : (2:ℝ)^(-1 : ℝ) = 1/2 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (7041/15625 : ℝ) ≤ 1/2 * ((9659361/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/2 * ((9659361/10000000 : ℝ))^3 ≤ 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/2 * ((1931873/2000000 : ℝ))^3 ≤ (225313/500000 : ℝ) := by norm_num
    have hmono : 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/2 * ((1931873/2000000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (2:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_2_4 : (217637/500000 : ℝ) ≤ (2:ℝ)^(-(6/5 : ℝ)) ∧
    (2:ℝ)^(-(6/5 : ℝ)) ≤ (108819/250000 : ℝ) := by
  have hq := q_bounds_2
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (2:ℝ) (by norm_num) 4]
  have hinv : (2:ℝ)^(-1 : ℝ) = 1/2 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (217637/500000 : ℝ) ≤ 1/2 * ((9659361/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/2 * ((9659361/10000000 : ℝ))^4 ≤ 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/2 * ((1931873/2000000 : ℝ))^4 ≤ (108819/250000 : ℝ) := by norm_num
    have hmono : 1/2 * ((2:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/2 * ((1931873/2000000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      have h0 : (0:ℝ) ≤ (2:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9659361/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_3_0 : (333333/1000000 : ℝ) ≤ (3:ℝ)^(-(1 : ℝ)) ∧
    (3:ℝ)^(-(1 : ℝ)) ≤ (166667/500000 : ℝ) := by
  have hq := q_bounds_3
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (3:ℝ) (by norm_num) 0]
  have hinv : (3:ℝ)^(-1 : ℝ) = 1/3 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (333333/1000000 : ℝ) ≤ 1/3 * ((4732753/5000000 : ℝ))^0 := by norm_num
    have hmono : 1/3 * ((4732753/5000000 : ℝ))^0 ≤ 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/3 * ((946551/1000000 : ℝ))^0 ≤ (166667/500000 : ℝ) := by norm_num
    have hmono : 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/3 * ((946551/1000000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (3:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_3_1 : (78879/250000 : ℝ) ≤ (3:ℝ)^(-(21/20 : ℝ)) ∧
    (3:ℝ)^(-(21/20 : ℝ)) ≤ (315517/1000000 : ℝ) := by
  have hq := q_bounds_3
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (3:ℝ) (by norm_num) 1]
  have hinv : (3:ℝ)^(-1 : ℝ) = 1/3 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (78879/250000 : ℝ) ≤ 1/3 * ((4732753/5000000 : ℝ))^1 := by norm_num
    have hmono : 1/3 * ((4732753/5000000 : ℝ))^1 ≤ 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/3 * ((946551/1000000 : ℝ))^1 ≤ (315517/1000000 : ℝ) := by norm_num
    have hmono : 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/3 * ((946551/1000000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (3:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_3_2 : (74663/250000 : ℝ) ≤ (3:ℝ)^(-(11/10 : ℝ)) ∧
    (3:ℝ)^(-(11/10 : ℝ)) ≤ (298653/1000000 : ℝ) := by
  have hq := q_bounds_3
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (3:ℝ) (by norm_num) 2]
  have hinv : (3:ℝ)^(-1 : ℝ) = 1/3 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (74663/250000 : ℝ) ≤ 1/3 * ((4732753/5000000 : ℝ))^2 := by norm_num
    have hmono : 1/3 * ((4732753/5000000 : ℝ))^2 ≤ 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/3 * ((946551/1000000 : ℝ))^2 ≤ (298653/1000000 : ℝ) := by norm_num
    have hmono : 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/3 * ((946551/1000000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (3:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_3_3 : (282689/1000000 : ℝ) ≤ (3:ℝ)^(-(23/20 : ℝ)) ∧
    (3:ℝ)^(-(23/20 : ℝ)) ≤ (282691/1000000 : ℝ) := by
  have hq := q_bounds_3
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (3:ℝ) (by norm_num) 3]
  have hinv : (3:ℝ)^(-1 : ℝ) = 1/3 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (282689/1000000 : ℝ) ≤ 1/3 * ((4732753/5000000 : ℝ))^3 := by norm_num
    have hmono : 1/3 * ((4732753/5000000 : ℝ))^3 ≤ 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/3 * ((946551/1000000 : ℝ))^3 ≤ (282691/1000000 : ℝ) := by norm_num
    have hmono : 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/3 * ((946551/1000000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (3:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_3_4 : (13379/50000 : ℝ) ≤ (3:ℝ)^(-(6/5 : ℝ)) ∧
    (3:ℝ)^(-(6/5 : ℝ)) ≤ (267581/1000000 : ℝ) := by
  have hq := q_bounds_3
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (3:ℝ) (by norm_num) 4]
  have hinv : (3:ℝ)^(-1 : ℝ) = 1/3 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (13379/50000 : ℝ) ≤ 1/3 * ((4732753/5000000 : ℝ))^4 := by norm_num
    have hmono : 1/3 * ((4732753/5000000 : ℝ))^4 ≤ 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/3 * ((946551/1000000 : ℝ))^4 ≤ (267581/1000000 : ℝ) := by norm_num
    have hmono : 1/3 * ((3:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/3 * ((946551/1000000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/3)
      have h0 : (0:ℝ) ≤ (3:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (4732753/5000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_4_0 : (1/4 : ℝ) ≤ (4:ℝ)^(-(1 : ℝ)) ∧
    (4:ℝ)^(-(1 : ℝ)) ≤ (1/4 : ℝ) := by
  have hq := q_bounds_4
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (4:ℝ) (by norm_num) 0]
  have hinv : (4:ℝ)^(-1 : ℝ) = 1/4 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (1/4 : ℝ) ≤ 1/4 * ((1166291/1250000 : ℝ))^0 := by norm_num
    have hmono : 1/4 * ((1166291/1250000 : ℝ))^0 ≤ 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/4 * ((2332583/2500000 : ℝ))^0 ≤ (1/4 : ℝ) := by norm_num
    have hmono : 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/4 * ((2332583/2500000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (4:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_4_1 : (116629/500000 : ℝ) ≤ (4:ℝ)^(-(21/20 : ℝ)) ∧
    (4:ℝ)^(-(21/20 : ℝ)) ≤ (233259/1000000 : ℝ) := by
  have hq := q_bounds_4
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (4:ℝ) (by norm_num) 1]
  have hinv : (4:ℝ)^(-1 : ℝ) = 1/4 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (116629/500000 : ℝ) ≤ 1/4 * ((1166291/1250000 : ℝ))^1 := by norm_num
    have hmono : 1/4 * ((1166291/1250000 : ℝ))^1 ≤ 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/4 * ((2332583/2500000 : ℝ))^1 ≤ (233259/1000000 : ℝ) := by norm_num
    have hmono : 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/4 * ((2332583/2500000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (4:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_4_2 : (217637/1000000 : ℝ) ≤ (4:ℝ)^(-(11/10 : ℝ)) ∧
    (4:ℝ)^(-(11/10 : ℝ)) ≤ (108819/500000 : ℝ) := by
  have hq := q_bounds_4
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (4:ℝ) (by norm_num) 2]
  have hinv : (4:ℝ)^(-1 : ℝ) = 1/4 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (217637/1000000 : ℝ) ≤ 1/4 * ((1166291/1250000 : ℝ))^2 := by norm_num
    have hmono : 1/4 * ((1166291/1250000 : ℝ))^2 ≤ 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/4 * ((2332583/2500000 : ℝ))^2 ≤ (108819/500000 : ℝ) := by norm_num
    have hmono : 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/4 * ((2332583/2500000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (4:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_4_3 : (101531/500000 : ℝ) ≤ (4:ℝ)^(-(23/20 : ℝ)) ∧
    (4:ℝ)^(-(23/20 : ℝ)) ≤ (25383/125000 : ℝ) := by
  have hq := q_bounds_4
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (4:ℝ) (by norm_num) 3]
  have hinv : (4:ℝ)^(-1 : ℝ) = 1/4 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (101531/500000 : ℝ) ≤ 1/4 * ((1166291/1250000 : ℝ))^3 := by norm_num
    have hmono : 1/4 * ((1166291/1250000 : ℝ))^3 ≤ 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/4 * ((2332583/2500000 : ℝ))^3 ≤ (25383/125000 : ℝ) := by norm_num
    have hmono : 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/4 * ((2332583/2500000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (4:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_4_4 : (23683/125000 : ℝ) ≤ (4:ℝ)^(-(6/5 : ℝ)) ∧
    (4:ℝ)^(-(6/5 : ℝ)) ≤ (37893/200000 : ℝ) := by
  have hq := q_bounds_4
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (4:ℝ) (by norm_num) 4]
  have hinv : (4:ℝ)^(-1 : ℝ) = 1/4 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (23683/125000 : ℝ) ≤ 1/4 * ((1166291/1250000 : ℝ))^4 := by norm_num
    have hmono : 1/4 * ((1166291/1250000 : ℝ))^4 ≤ 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/4 * ((2332583/2500000 : ℝ))^4 ≤ (37893/200000 : ℝ) := by norm_num
    have hmono : 1/4 * ((4:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/4 * ((2332583/2500000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
      have h0 : (0:ℝ) ≤ (4:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (1166291/1250000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_5_0 : (1/5 : ℝ) ≤ (5:ℝ)^(-(1 : ℝ)) ∧
    (5:ℝ)^(-(1 : ℝ)) ≤ (1/5 : ℝ) := by
  have hq := q_bounds_5
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (5:ℝ) (by norm_num) 0]
  have hinv : (5:ℝ)^(-1 : ℝ) = 1/5 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (1/5 : ℝ) ≤ 1/5 * ((9226807/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/5 * ((9226807/10000000 : ℝ))^0 ≤ 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/5 * ((922681/1000000 : ℝ))^0 ≤ (1/5 : ℝ) := by norm_num
    have hmono : 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/5 * ((922681/1000000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (5:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_5_1 : (23067/125000 : ℝ) ≤ (5:ℝ)^(-(21/20 : ℝ)) ∧
    (5:ℝ)^(-(21/20 : ℝ)) ≤ (184537/1000000 : ℝ) := by
  have hq := q_bounds_5
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (5:ℝ) (by norm_num) 1]
  have hinv : (5:ℝ)^(-1 : ℝ) = 1/5 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (23067/125000 : ℝ) ≤ 1/5 * ((9226807/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/5 * ((9226807/10000000 : ℝ))^1 ≤ 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/5 * ((922681/1000000 : ℝ))^1 ≤ (184537/1000000 : ℝ) := by norm_num
    have hmono : 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/5 * ((922681/1000000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (5:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_5_2 : (170267/1000000 : ℝ) ≤ (5:ℝ)^(-(11/10 : ℝ)) ∧
    (5:ℝ)^(-(11/10 : ℝ)) ≤ (170269/1000000 : ℝ) := by
  have hq := q_bounds_5
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (5:ℝ) (by norm_num) 2]
  have hinv : (5:ℝ)^(-1 : ℝ) = 1/5 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (170267/1000000 : ℝ) ≤ 1/5 * ((9226807/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/5 * ((9226807/10000000 : ℝ))^2 ≤ 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/5 * ((922681/1000000 : ℝ))^2 ≤ (170269/1000000 : ℝ) := by norm_num
    have hmono : 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/5 * ((922681/1000000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (5:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_5_3 : (78551/500000 : ℝ) ≤ (5:ℝ)^(-(23/20 : ℝ)) ∧
    (5:ℝ)^(-(23/20 : ℝ)) ≤ (9819/62500 : ℝ) := by
  have hq := q_bounds_5
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (5:ℝ) (by norm_num) 3]
  have hinv : (5:ℝ)^(-1 : ℝ) = 1/5 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (78551/500000 : ℝ) ≤ 1/5 * ((9226807/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/5 * ((9226807/10000000 : ℝ))^3 ≤ 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/5 * ((922681/1000000 : ℝ))^3 ≤ (9819/62500 : ℝ) := by norm_num
    have hmono : 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/5 * ((922681/1000000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (5:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_5_4 : (28991/200000 : ℝ) ≤ (5:ℝ)^(-(6/5 : ℝ)) ∧
    (5:ℝ)^(-(6/5 : ℝ)) ≤ (144957/1000000 : ℝ) := by
  have hq := q_bounds_5
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (5:ℝ) (by norm_num) 4]
  have hinv : (5:ℝ)^(-1 : ℝ) = 1/5 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (28991/200000 : ℝ) ≤ 1/5 * ((9226807/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/5 * ((9226807/10000000 : ℝ))^4 ≤ 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/5 * ((922681/1000000 : ℝ))^4 ≤ (144957/1000000 : ℝ) := by norm_num
    have hmono : 1/5 * ((5:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/5 * ((922681/1000000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/5)
      have h0 : (0:ℝ) ≤ (5:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9226807/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_6_0 : (83333/500000 : ℝ) ≤ (6:ℝ)^(-(1 : ℝ)) ∧
    (6:ℝ)^(-(1 : ℝ)) ≤ (166667/1000000 : ℝ) := by
  have hq := q_bounds_6
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (6:ℝ) (by norm_num) 0]
  have hinv : (6:ℝ)^(-1 : ℝ) = 1/6 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (83333/500000 : ℝ) ≤ 1/6 * ((9143077/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/6 * ((9143077/10000000 : ℝ))^0 ≤ 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/6 * ((228577/250000 : ℝ))^0 ≤ (166667/1000000 : ℝ) := by norm_num
    have hmono : 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/6 * ((228577/250000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (6:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_6_1 : (2381/15625 : ℝ) ≤ (6:ℝ)^(-(21/20 : ℝ)) ∧
    (6:ℝ)^(-(21/20 : ℝ)) ≤ (30477/200000 : ℝ) := by
  have hq := q_bounds_6
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (6:ℝ) (by norm_num) 1]
  have hinv : (6:ℝ)^(-1 : ℝ) = 1/6 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (2381/15625 : ℝ) ≤ 1/6 * ((9143077/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/6 * ((9143077/10000000 : ℝ))^1 ≤ 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/6 * ((228577/250000 : ℝ))^1 ≤ (30477/200000 : ℝ) := by norm_num
    have hmono : 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/6 * ((228577/250000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (6:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_6_2 : (69663/500000 : ℝ) ≤ (6:ℝ)^(-(11/10 : ℝ)) ∧
    (6:ℝ)^(-(11/10 : ℝ)) ≤ (139327/1000000 : ℝ) := by
  have hq := q_bounds_6
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (6:ℝ) (by norm_num) 2]
  have hinv : (6:ℝ)^(-1 : ℝ) = 1/6 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (69663/500000 : ℝ) ≤ 1/6 * ((9143077/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/6 * ((9143077/10000000 : ℝ))^2 ≤ 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/6 * ((228577/250000 : ℝ))^2 ≤ (139327/1000000 : ℝ) := by norm_num
    have hmono : 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/6 * ((228577/250000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (6:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_6_3 : (127387/1000000 : ℝ) ≤ (6:ℝ)^(-(23/20 : ℝ)) ∧
    (6:ℝ)^(-(23/20 : ℝ)) ≤ (31847/250000 : ℝ) := by
  have hq := q_bounds_6
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (6:ℝ) (by norm_num) 3]
  have hinv : (6:ℝ)^(-1 : ℝ) = 1/6 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (127387/1000000 : ℝ) ≤ 1/6 * ((9143077/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/6 * ((9143077/10000000 : ℝ))^3 ≤ 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/6 * ((228577/250000 : ℝ))^3 ≤ (31847/250000 : ℝ) := by norm_num
    have hmono : 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/6 * ((228577/250000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (6:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_6_4 : (116471/1000000 : ℝ) ≤ (6:ℝ)^(-(6/5 : ℝ)) ∧
    (6:ℝ)^(-(6/5 : ℝ)) ≤ (14559/125000 : ℝ) := by
  have hq := q_bounds_6
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (6:ℝ) (by norm_num) 4]
  have hinv : (6:ℝ)^(-1 : ℝ) = 1/6 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (116471/1000000 : ℝ) ≤ 1/6 * ((9143077/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/6 * ((9143077/10000000 : ℝ))^4 ≤ 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/6 * ((228577/250000 : ℝ))^4 ≤ (14559/125000 : ℝ) := by norm_num
    have hmono : 1/6 * ((6:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/6 * ((228577/250000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/6)
      have h0 : (0:ℝ) ≤ (6:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9143077/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_7_0 : (142857/1000000 : ℝ) ≤ (7:ℝ)^(-(1 : ℝ)) ∧
    (7:ℝ)^(-(1 : ℝ)) ≤ (71429/500000 : ℝ) := by
  have hq := q_bounds_7
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (7:ℝ) (by norm_num) 0]
  have hinv : (7:ℝ)^(-1 : ℝ) = 1/7 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (142857/1000000 : ℝ) ≤ 1/7 * ((9072877/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/7 * ((9072877/10000000 : ℝ))^0 ≤ 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/7 * ((113411/125000 : ℝ))^0 ≤ (71429/500000 : ℝ) := by norm_num
    have hmono : 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/7 * ((113411/125000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (7:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_7_1 : (32403/250000 : ℝ) ≤ (7:ℝ)^(-(21/20 : ℝ)) ∧
    (7:ℝ)^(-(21/20 : ℝ)) ≤ (129613/1000000 : ℝ) := by
  have hq := q_bounds_7
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (7:ℝ) (by norm_num) 1]
  have hinv : (7:ℝ)^(-1 : ℝ) = 1/7 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (32403/250000 : ℝ) ≤ 1/7 * ((9072877/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/7 * ((9072877/10000000 : ℝ))^1 ≤ 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/7 * ((113411/125000 : ℝ))^1 ≤ (129613/1000000 : ℝ) := by norm_num
    have hmono : 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/7 * ((113411/125000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (7:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_7_2 : (23519/200000 : ℝ) ≤ (7:ℝ)^(-(11/10 : ℝ)) ∧
    (7:ℝ)^(-(11/10 : ℝ)) ≤ (29399/250000 : ℝ) := by
  have hq := q_bounds_7
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (7:ℝ) (by norm_num) 2]
  have hinv : (7:ℝ)^(-1 : ℝ) = 1/7 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (23519/200000 : ℝ) ≤ 1/7 * ((9072877/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/7 * ((9072877/10000000 : ℝ))^2 ≤ 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/7 * ((113411/125000 : ℝ))^2 ≤ (29399/250000 : ℝ) := by norm_num
    have hmono : 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/7 * ((113411/125000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (7:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_7_3 : (106693/1000000 : ℝ) ≤ (7:ℝ)^(-(23/20 : ℝ)) ∧
    (7:ℝ)^(-(23/20 : ℝ)) ≤ (53347/500000 : ℝ) := by
  have hq := q_bounds_7
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (7:ℝ) (by norm_num) 3]
  have hinv : (7:ℝ)^(-1 : ℝ) = 1/7 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (106693/1000000 : ℝ) ≤ 1/7 * ((9072877/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/7 * ((9072877/10000000 : ℝ))^3 ≤ 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/7 * ((113411/125000 : ℝ))^3 ≤ (53347/500000 : ℝ) := by norm_num
    have hmono : 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/7 * ((113411/125000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (7:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_7_4 : (96801/1000000 : ℝ) ≤ (7:ℝ)^(-(6/5 : ℝ)) ∧
    (7:ℝ)^(-(6/5 : ℝ)) ≤ (48401/500000 : ℝ) := by
  have hq := q_bounds_7
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (7:ℝ) (by norm_num) 4]
  have hinv : (7:ℝ)^(-1 : ℝ) = 1/7 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (96801/1000000 : ℝ) ≤ 1/7 * ((9072877/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/7 * ((9072877/10000000 : ℝ))^4 ≤ 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/7 * ((113411/125000 : ℝ))^4 ≤ (48401/500000 : ℝ) := by norm_num
    have hmono : 1/7 * ((7:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/7 * ((113411/125000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/7)
      have h0 : (0:ℝ) ≤ (7:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9072877/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_8_0 : (1/8 : ℝ) ≤ (8:ℝ)^(-(1 : ℝ)) ∧
    (8:ℝ)^(-(1 : ℝ)) ≤ (1/8 : ℝ) := by
  have hq := q_bounds_8
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (8:ℝ) (by norm_num) 0]
  have hinv : (8:ℝ)^(-1 : ℝ) = 1/8 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (1/8 : ℝ) ≤ 1/8 * ((9012503/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/8 * ((9012503/10000000 : ℝ))^0 ≤ 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/8 * ((4506253/5000000 : ℝ))^0 ≤ (1/8 : ℝ) := by norm_num
    have hmono : 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/8 * ((4506253/5000000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (8:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_8_1 : (7041/62500 : ℝ) ≤ (8:ℝ)^(-(21/20 : ℝ)) ∧
    (8:ℝ)^(-(21/20 : ℝ)) ≤ (112657/1000000 : ℝ) := by
  have hq := q_bounds_8
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (8:ℝ) (by norm_num) 1]
  have hinv : (8:ℝ)^(-1 : ℝ) = 1/8 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (7041/62500 : ℝ) ≤ 1/8 * ((9012503/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/8 * ((9012503/10000000 : ℝ))^1 ≤ 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/8 * ((4506253/5000000 : ℝ))^1 ≤ (112657/1000000 : ℝ) := by norm_num
    have hmono : 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/8 * ((4506253/5000000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (8:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_8_2 : (101531/1000000 : ℝ) ≤ (8:ℝ)^(-(11/10 : ℝ)) ∧
    (8:ℝ)^(-(11/10 : ℝ)) ≤ (25383/250000 : ℝ) := by
  have hq := q_bounds_8
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (8:ℝ) (by norm_num) 2]
  have hinv : (8:ℝ)^(-1 : ℝ) = 1/8 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (101531/1000000 : ℝ) ≤ 1/8 * ((9012503/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/8 * ((9012503/10000000 : ℝ))^2 ≤ 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/8 * ((4506253/5000000 : ℝ))^2 ≤ (25383/250000 : ℝ) := by norm_num
    have hmono : 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/8 * ((4506253/5000000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (8:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_8_3 : (18301/200000 : ℝ) ≤ (8:ℝ)^(-(23/20 : ℝ)) ∧
    (8:ℝ)^(-(23/20 : ℝ)) ≤ (45753/500000 : ℝ) := by
  have hq := q_bounds_8
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (8:ℝ) (by norm_num) 3]
  have hinv : (8:ℝ)^(-1 : ℝ) = 1/8 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (18301/200000 : ℝ) ≤ 1/8 * ((9012503/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/8 * ((9012503/10000000 : ℝ))^3 ≤ 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/8 * ((4506253/5000000 : ℝ))^3 ≤ (45753/500000 : ℝ) := by norm_num
    have hmono : 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/8 * ((4506253/5000000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (8:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_8_4 : (82469/1000000 : ℝ) ≤ (8:ℝ)^(-(6/5 : ℝ)) ∧
    (8:ℝ)^(-(6/5 : ℝ)) ≤ (8247/100000 : ℝ) := by
  have hq := q_bounds_8
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (8:ℝ) (by norm_num) 4]
  have hinv : (8:ℝ)^(-1 : ℝ) = 1/8 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (82469/1000000 : ℝ) ≤ 1/8 * ((9012503/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/8 * ((9012503/10000000 : ℝ))^4 ≤ 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/8 * ((4506253/5000000 : ℝ))^4 ≤ (8247/100000 : ℝ) := by norm_num
    have hmono : 1/8 * ((8:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/8 * ((4506253/5000000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/8)
      have h0 : (0:ℝ) ≤ (8:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (9012503/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_9_0 : (111111/1000000 : ℝ) ≤ (9:ℝ)^(-(1 : ℝ)) ∧
    (9:ℝ)^(-(1 : ℝ)) ≤ (13889/125000 : ℝ) := by
  have hq := q_bounds_9
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (9:ℝ) (by norm_num) 0]
  have hinv : (9:ℝ)^(-1 : ℝ) = 1/9 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (111111/1000000 : ℝ) ≤ 1/9 * ((8959583/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/9 * ((8959583/10000000 : ℝ))^0 ≤ 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/9 * ((4479793/5000000 : ℝ))^0 ≤ (13889/125000 : ℝ) := by norm_num
    have hmono : 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/9 * ((4479793/5000000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (9:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_9_1 : (1991/20000 : ℝ) ≤ (9:ℝ)^(-(21/20 : ℝ)) ∧
    (9:ℝ)^(-(21/20 : ℝ)) ≤ (99551/1000000 : ℝ) := by
  have hq := q_bounds_9
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (9:ℝ) (by norm_num) 1]
  have hinv : (9:ℝ)^(-1 : ℝ) = 1/9 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (1991/20000 : ℝ) ≤ 1/9 * ((8959583/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/9 * ((8959583/10000000 : ℝ))^1 ≤ 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/9 * ((4479793/5000000 : ℝ))^1 ≤ (99551/1000000 : ℝ) := by norm_num
    have hmono : 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/9 * ((4479793/5000000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (9:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_9_2 : (89193/1000000 : ℝ) ≤ (9:ℝ)^(-(11/10 : ℝ)) ∧
    (9:ℝ)^(-(11/10 : ℝ)) ≤ (44597/500000 : ℝ) := by
  have hq := q_bounds_9
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (9:ℝ) (by norm_num) 2]
  have hinv : (9:ℝ)^(-1 : ℝ) = 1/9 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (89193/1000000 : ℝ) ≤ 1/9 * ((8959583/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/9 * ((8959583/10000000 : ℝ))^2 ≤ 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/9 * ((4479793/5000000 : ℝ))^2 ≤ (44597/500000 : ℝ) := by norm_num
    have hmono : 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/9 * ((4479793/5000000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (9:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_9_3 : (79913/1000000 : ℝ) ≤ (9:ℝ)^(-(23/20 : ℝ)) ∧
    (9:ℝ)^(-(23/20 : ℝ)) ≤ (39957/500000 : ℝ) := by
  have hq := q_bounds_9
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (9:ℝ) (by norm_num) 3]
  have hinv : (9:ℝ)^(-1 : ℝ) = 1/9 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (79913/1000000 : ℝ) ≤ 1/9 * ((8959583/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/9 * ((8959583/10000000 : ℝ))^3 ≤ 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/9 * ((4479793/5000000 : ℝ))^3 ≤ (39957/500000 : ℝ) := by norm_num
    have hmono : 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/9 * ((4479793/5000000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (9:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_9_4 : (71599/1000000 : ℝ) ≤ (9:ℝ)^(-(6/5 : ℝ)) ∧
    (9:ℝ)^(-(6/5 : ℝ)) ≤ (179/2500 : ℝ) := by
  have hq := q_bounds_9
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (9:ℝ) (by norm_num) 4]
  have hinv : (9:ℝ)^(-1 : ℝ) = 1/9 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (71599/1000000 : ℝ) ≤ 1/9 * ((8959583/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/9 * ((8959583/10000000 : ℝ))^4 ≤ 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/9 * ((4479793/5000000 : ℝ))^4 ≤ (179/2500 : ℝ) := by norm_num
    have hmono : 1/9 * ((9:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/9 * ((4479793/5000000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/9)
      have h0 : (0:ℝ) ≤ (9:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8959583/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith

private lemma p_bounds_10_0 : (1/10 : ℝ) ≤ (10:ℝ)^(-(1 : ℝ)) ∧
    (10:ℝ)^(-(1 : ℝ)) ≤ (1/10 : ℝ) := by
  have hq := q_bounds_10
  rw [show (-(1 : ℝ)) = -(1 + ((0:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (10:ℝ) (by norm_num) 0]
  have hinv : (10:ℝ)^(-1 : ℝ) = 1/10 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (1/10 : ℝ) ≤ 1/10 * ((8912507/10000000 : ℝ))^0 := by norm_num
    have hmono : 1/10 * ((8912507/10000000 : ℝ))^0 ≤ 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 0
    linarith
  · have hpu : 1/10 * ((8912511/10000000 : ℝ))^0 ≤ (1/10 : ℝ) := by norm_num
    have hmono : 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^0 ≤ 1/10 * ((8912511/10000000 : ℝ))^0 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 0
    linarith

private lemma p_bounds_10_1 : (713/8000 : ℝ) ≤ (10:ℝ)^(-(21/20 : ℝ)) ∧
    (10:ℝ)^(-(21/20 : ℝ)) ≤ (44563/500000 : ℝ) := by
  have hq := q_bounds_10
  rw [show (-(21/20 : ℝ)) = -(1 + ((1:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (10:ℝ) (by norm_num) 1]
  have hinv : (10:ℝ)^(-1 : ℝ) = 1/10 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (713/8000 : ℝ) ≤ 1/10 * ((8912507/10000000 : ℝ))^1 := by norm_num
    have hmono : 1/10 * ((8912507/10000000 : ℝ))^1 ≤ 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 1
    linarith
  · have hpu : 1/10 * ((8912511/10000000 : ℝ))^1 ≤ (44563/500000 : ℝ) := by norm_num
    have hmono : 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^1 ≤ 1/10 * ((8912511/10000000 : ℝ))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 1
    linarith

private lemma p_bounds_10_2 : (9929/125000 : ℝ) ≤ (10:ℝ)^(-(11/10 : ℝ)) ∧
    (10:ℝ)^(-(11/10 : ℝ)) ≤ (79433/1000000 : ℝ) := by
  have hq := q_bounds_10
  rw [show (-(11/10 : ℝ)) = -(1 + ((2:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (10:ℝ) (by norm_num) 2]
  have hinv : (10:ℝ)^(-1 : ℝ) = 1/10 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (9929/125000 : ℝ) ≤ 1/10 * ((8912507/10000000 : ℝ))^2 := by norm_num
    have hmono : 1/10 * ((8912507/10000000 : ℝ))^2 ≤ 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 2
    linarith
  · have hpu : 1/10 * ((8912511/10000000 : ℝ))^2 ≤ (79433/1000000 : ℝ) := by norm_num
    have hmono : 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^2 ≤ 1/10 * ((8912511/10000000 : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 2
    linarith

private lemma p_bounds_10_3 : (35397/500000 : ℝ) ≤ (10:ℝ)^(-(23/20 : ℝ)) ∧
    (10:ℝ)^(-(23/20 : ℝ)) ≤ (14159/200000 : ℝ) := by
  have hq := q_bounds_10
  rw [show (-(23/20 : ℝ)) = -(1 + ((3:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (10:ℝ) (by norm_num) 3]
  have hinv : (10:ℝ)^(-1 : ℝ) = 1/10 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (35397/500000 : ℝ) ≤ 1/10 * ((8912507/10000000 : ℝ))^3 := by norm_num
    have hmono : 1/10 * ((8912507/10000000 : ℝ))^3 ≤ 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 3
    linarith
  · have hpu : 1/10 * ((8912511/10000000 : ℝ))^3 ≤ (14159/200000 : ℝ) := by norm_num
    have hmono : 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^3 ≤ 1/10 * ((8912511/10000000 : ℝ))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 3
    linarith

private lemma p_bounds_10_4 : (12619/200000 : ℝ) ≤ (10:ℝ)^(-(6/5 : ℝ)) ∧
    (10:ℝ)^(-(6/5 : ℝ)) ≤ (7887/125000 : ℝ) := by
  have hq := q_bounds_10
  rw [show (-(6/5 : ℝ)) = -(1 + ((4:ℕ):ℝ)/20) by push_cast; ring]
  rw [rpow_step (10:ℝ) (by norm_num) 4]
  have hinv : (10:ℝ)^(-1 : ℝ) = 1/10 := by norm_num
  rw [hinv]
  constructor
  · have hpl : (12619/200000 : ℝ) ≤ 1/10 * ((8912507/10000000 : ℝ))^4 := by norm_num
    have hmono : 1/10 * ((8912507/10000000 : ℝ))^4 ≤ 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      exact pow_le_pow_left₀ h0 hq.1 4
    linarith
  · have hpu : 1/10 * ((8912511/10000000 : ℝ))^4 ≤ (7887/125000 : ℝ) := by norm_num
    have hmono : 1/10 * ((10:ℝ)^(-(1/20 : ℝ)))^4 ≤ 1/10 * ((8912511/10000000 : ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/10)
      have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
        have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
        linarith [hq.1, hq0]
      exact pow_le_pow_left₀ h0 hq.2 4
    linarith


/-- Real part of the term sum, as a real cosine sum. -/
private lemma sum_re_eq (K : ℕ) :
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re =
      ∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(1 + ((K:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log n)) := by
  have h1 : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re =
      ∑ n ∈ Finset.Icc (1:ℕ) 10, ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re := by
    simpa using map_sum Complex.reCLM
      (fun n => (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) (Finset.Icc (1:ℕ) 10)
  rw [h1]
  exact Finset.sum_congr rfl (fun n hn => by
    rw [cpow_inv_re n (Finset.mem_Icc.mp hn).1 (1 + ((K:ℕ):ℝ)/20) (3/2)])

/-- Imaginary part of the term sum, as a real sine sum. -/
private lemma sum_im_eq (K : ℕ) :
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im =
      ∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(1 + ((K:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log n))) := by
  have h1 : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im =
      ∑ n ∈ Finset.Icc (1:ℕ) 10, ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im := by
    simpa using map_sum Complex.imCLM
      (fun n => (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) (Finset.Icc (1:ℕ) 10)
  rw [h1]
  exact Finset.sum_congr rfl (fun n hn => by
    rw [cpow_inv_im n (Finset.mem_Icc.mp hn).1 (1 + ((K:ℕ):ℝ)/20) (3/2)])


/-- The `y = -3/2` sum has the same real part as the `y = 3/2` sum. -/
private lemma sum_neg_re (K : ℕ) :
    (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re =
      (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re := by
  have h2 : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re =
      ∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re := by
    simpa using map_sum Complex.reCLM
      (fun n => (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) (Finset.Icc (1:ℕ) 10)
  have h1 : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re =
      ∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re := by
    simpa using map_sum Complex.reCLM
      (fun n => (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) (Finset.Icc (1:ℕ) 10)
  rw [h2, h1]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [cpow_inv_re n (Finset.mem_Icc.mp hn).1 (1 + ((K:ℕ):ℝ)/20) (-(3/2)),
    cpow_inv_re n (Finset.mem_Icc.mp hn).1 (1 + ((K:ℕ):ℝ)/20) (3/2)]
  have harg : (-(3/2) * Real.log (n:ℝ) : ℝ) = -((3/2) * Real.log (n:ℝ)) := by ring
  rw [harg, Real.cos_neg]

/-- The `y = -3/2` sum has the negated imaginary part of the `y = 3/2` sum. -/
private lemma sum_neg_im (K : ℕ) :
    (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im =
      -((∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im) := by
  have h2 : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im =
      ∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im := by
    simpa using map_sum Complex.imCLM
      (fun n => (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) (Finset.Icc (1:ℕ) 10)
  have h1 : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im =
      ∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im := by
    simpa using map_sum Complex.imCLM
      (fun n => (1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) (Finset.Icc (1:ℕ) 10)
  rw [h2, h1]
  have : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im) =
      ∑ n ∈ Finset.Icc (1:ℕ) 10,
        (-((1:ℂ)/(n:ℂ)^(((1 + ((K:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [cpow_inv_im n (Finset.mem_Icc.mp hn).1 (1 + ((K:ℕ):ℝ)/20) (-(3/2)),
      cpow_inv_im n (Finset.mem_Icc.mp hn).1 (1 + ((K:ℕ):ℝ)/20) (3/2)]
    have harg : (-(3/2) * Real.log (n:ℝ) : ℝ) = -((3/2) * Real.log (n:ℝ)) := by ring
    rw [harg, Real.sin_neg]
    ring
  rw [this, Finset.sum_neg_distrib]

set_option maxHeartbeats 400000 in
private lemma are_aim_0 :
    (3351/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ≤ (3399/10000 : ℝ) ∧
    (-11769/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ≤ (-11721/10000 : ℝ) := by
  have hSre := sum_re_eq 0
  have hSim := sum_im_eq 0
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have eSre : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log n)))
      = ((1:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 1)) + ((2:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 2)) + ((3:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 3)) + ((4:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 4)) + ((5:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 5)) + ((6:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 6)) + ((7:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 7)) + ((8:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 8)) + ((9:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 9)) + ((10:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 10)) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have eSim : (∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log n))))
      = (-((1:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 1))) + (-((2:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 2))) + (-((3:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 3))) + (-((4:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 4))) + (-((5:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 5))) + (-((6:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 6))) + (-((7:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 7))) + (-((8:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 8))) + (-((9:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 9))) + (-((10:ℝ)^(-(1 + ((0:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 10))) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have hexpK : ((1 + ((0:ℕ):ℝ)/20) : ℝ) = (1 : ℝ) := by norm_num
  rw [hSre, eSre, hSim, eSim]
  simp only [hexpK]
  clear hSre hSim eSre eSim hIcc hexpK
  set R1 : ℝ := ((1:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 1)) with hR1
  set R2 : ℝ := ((2:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 2)) with hR2
  set R3 : ℝ := ((3:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 3)) with hR3
  set R4 : ℝ := ((4:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 4)) with hR4
  set R5 : ℝ := ((5:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 5)) with hR5
  set R6 : ℝ := ((6:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 6)) with hR6
  set R7 : ℝ := ((7:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 7)) with hR7
  set R8 : ℝ := ((8:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 8)) with hR8
  set R9 : ℝ := ((9:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 9)) with hR9
  set R10 : ℝ := ((10:ℝ)^(-(1 : ℝ)) * Real.cos ((3/2) * Real.log 10)) with hR10
  set J1 : ℝ := (-((1:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 1))) with hJ1
  set J2 : ℝ := (-((2:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 2))) with hJ2
  set J3 : ℝ := (-((3:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 3))) with hJ3
  set J4 : ℝ := (-((4:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 4))) with hJ4
  set J5 : ℝ := (-((5:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 5))) with hJ5
  set J6 : ℝ := (-((6:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 6))) with hJ6
  set J7 : ℝ := (-((7:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 7))) with hJ7
  set J8 : ℝ := (-((8:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 8))) with hJ8
  set J9 : ℝ := (-((9:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 9))) with hJ9
  set J10 : ℝ := (-((10:ℝ)^(-(1 : ℝ)) * Real.sin ((3/2) * Real.log 10))) with hJ10
  have hRb1 : (1:ℝ) ≤ R1 ∧ R1 ≤ 1 := by rw [hR1]; simp [Real.log_one]
  have hJb1 : (0:ℝ) ≤ J1 ∧ J1 ≤ 0 := by rw [hJ1]; simp [Real.log_one]
  have hRb2 : (2527/10000 : ℝ) ≤ R2 ∧ R2 ≤ (1269/5000 : ℝ) := by
    rw [hR2]
    have hp := p_bounds_2_0
    have hc := cos_bounds_2
    have hc' : (505479/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 2) ∧
        Real.cos ((3/2) * Real.log 2) ≤ (507479/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 2))
      (1/2 : ℝ) (1/2 : ℝ) (505479/1000000 : ℝ) (507479/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb2 : (-4317/10000 : ℝ) ≤ J2 ∧ J2 ≤ (-2153/5000 : ℝ) := by
    rw [hJ2]
    have hp := p_bounds_2_0
    have hc := sin_bounds_2
    have hc' : (215313/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 2) ∧
        Real.sin ((3/2) * Real.log 2) ≤ (215813/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 2))
      (1/2 : ℝ) (1/2 : ℝ) (215313/250000 : ℝ) (215813/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb3 : (-261/10000 : ℝ) ≤ R3 ∧ R3 ≤ (-253/10000 : ℝ) := by
    rw [hR3]
    have hp := p_bounds_3_0
    have hc := cos_bounds_3
    have hc' : (-78027/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 3) ∧
        Real.cos ((3/2) * Real.log 3) ≤ (-76027/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((3:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 3))
      (333333/1000000 : ℝ) (166667/500000 : ℝ) (-78027/1000000 : ℝ) (-76027/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb3 : (-3327/10000 : ℝ) ≤ J3 ∧ J3 ≤ (-83/250 : ℝ) := by
    rw [hJ3]
    have hp := p_bounds_3_0
    have hc := sin_bounds_3
    have hc' : (996029/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 3) ∧
        Real.sin ((3/2) * Real.log 3) ≤ (998029/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((3:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 3))
      (333333/1000000 : ℝ) (166667/500000 : ℝ) (996029/1000000 : ℝ) (998029/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb4 : (-61/500 : ℝ) ≤ R4 ∧ R4 ≤ (-607/5000 : ℝ) := by
    rw [hR4]
    have hp := p_bounds_4_0
    have hc := cos_bounds_4
    have hc' : (-243979/500000 : ℝ) ≤ Real.cos ((3/2) * Real.log 4) ∧
        Real.cos ((3/2) * Real.log 4) ≤ (-242979/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((4:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 4))
      (1/4 : ℝ) (1/4 : ℝ) (-243979/500000 : ℝ) (-242979/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb4 : (-2187/10000 : ℝ) ≤ J4 ∧ J4 ≤ (-2181/10000 : ℝ) := by
    rw [hJ4]
    have hp := p_bounds_4_0
    have hc := sin_bounds_4
    have hc' : (34897/40000 : ℝ) ≤ Real.sin ((3/2) * Real.log 4) ∧
        Real.sin ((3/2) * Real.log 4) ≤ (34977/40000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((4:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 4))
      (1/4 : ℝ) (1/4 : ℝ) (34897/40000 : ℝ) (34977/40000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb5 : (-187/1250 : ℝ) ≤ R5 ∧ R5 ≤ (-1491/10000 : ℝ) := by
    rw [hR5]
    have hp := p_bounds_5_0
    have hc := cos_bounds_5
    have hc' : (-186961/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 5) ∧
        Real.cos ((3/2) * Real.log 5) ≤ (-186461/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((5:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 5))
      (1/5 : ℝ) (1/5 : ℝ) (-186961/250000 : ℝ) (-186461/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb5 : (-333/2500 : ℝ) ≤ J5 ∧ J5 ≤ (-1327/10000 : ℝ) := by
    rw [hJ5]
    have hp := p_bounds_5_0
    have hc := sin_bounds_5
    have hc' : (663999/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 5) ∧
        Real.sin ((3/2) * Real.log 5) ≤ (665999/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((5:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 5))
      (1/5 : ℝ) (1/5 : ℝ) (663999/1000000 : ℝ) (665999/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb6 : (-3/20 : ℝ) ≤ R6 ∧ R6 ≤ (-187/1250 : ℝ) := by
    rw [hR6]
    have hp := p_bounds_6_0
    have hc := cos_bounds_6
    have hc' : (-899703/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 6) ∧
        Real.cos ((3/2) * Real.log 6) ≤ (-897703/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((6:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 6))
      (83333/500000 : ℝ) (166667/1000000 : ℝ) (-899703/1000000 : ℝ) (-897703/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb6 : (-733/10000 : ℝ) ≤ J6 ∧ J6 ≤ (-729/10000 : ℝ) := by
    rw [hJ6]
    have hp := p_bounds_6_0
    have hc := sin_bounds_6
    have hc' : (437557/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 6) ∧
        Real.sin ((3/2) * Real.log 6) ≤ (439557/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((6:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 6))
      (83333/500000 : ℝ) (166667/1000000 : ℝ) (437557/1000000 : ℝ) (439557/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb7 : (-279/2000 : ℝ) ≤ R7 ∧ R7 ≤ (-1391/10000 : ℝ) := by
    rw [hR7]
    have hp := p_bounds_7_0
    have hc := cos_bounds_7
    have hc' : (-244071/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 7) ∧
        Real.cos ((3/2) * Real.log 7) ≤ (-243571/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((7:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 7))
      (142857/1000000 : ℝ) (71429/500000 : ℝ) (-244071/250000 : ℝ) (-243571/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb7 : (-159/5000 : ℝ) ≤ J7 ∧ J7 ≤ (-157/5000 : ℝ) := by
    rw [hJ7]
    have hp := p_bounds_7_0
    have hc := sin_bounds_7
    have hc' : (109977/500000 : ℝ) ≤ Real.sin ((3/2) * Real.log 7) ∧
        Real.sin ((3/2) * Real.log 7) ≤ (110977/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((7:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 7))
      (142857/1000000 : ℝ) (71429/500000 : ℝ) (109977/500000 : ℝ) (110977/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb8 : (-1251/10000 : ℝ) ≤ R8 ∧ R8 ≤ (-78/625 : ℝ) := by
    rw [hR8]
    have hp := p_bounds_8_0
    have hc := cos_bounds_8
    have hc' : (-1000747/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 8) ∧
        Real.cos ((3/2) * Real.log 8) ≤ (-998747/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((8:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 8))
      (1/8 : ℝ) (1/8 : ℝ) (-1000747/1000000 : ℝ) (-998747/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb8 : (-3/1000 : ℝ) ≤ J8 ∧ J8 ≤ (-13/5000 : ℝ) := by
    rw [hJ8]
    have hp := p_bounds_8_0
    have hc := sin_bounds_8
    have hc' : (2149/100000 : ℝ) ≤ Real.sin ((3/2) * Real.log 8) ∧
        Real.sin ((3/2) * Real.log 8) ≤ (2349/100000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((8:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 8))
      (1/8 : ℝ) (1/8 : ℝ) (2149/100000 : ℝ) (2349/100000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb9 : (-11/100 : ℝ) ≤ R9 ∧ R9 ≤ (-137/1250 : ℝ) := by
    rw [hR9]
    have hp := p_bounds_9_0
    have hc := cos_bounds_9
    have hc' : (-989133/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 9) ∧
        Real.cos ((3/2) * Real.log 9) ≤ (-987133/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 9))
      (111111/1000000 : ℝ) (13889/125000 : ℝ) (-989133/1000000 : ℝ) (-987133/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb9 : (169/10000 : ℝ) ≤ J9 ∧ J9 ≤ (43/2500 : ℝ) := by
    rw [hJ9]
    have hp := p_bounds_9_0
    have hc := sin_bounds_9
    have hc' : (-154599/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 9) ∧
        Real.sin ((3/2) * Real.log 9) ≤ (-152599/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 9))
      (111111/1000000 : ℝ) (13889/125000 : ℝ) (-154599/1000000 : ℝ) (-152599/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb10 : (-953/10000 : ℝ) ≤ R10 ∧ R10 ≤ (-19/200 : ℝ) := by
    rw [hR10]
    have hp := p_bounds_10_0
    have hc := cos_bounds_10
    have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(1 : ℝ))) (Real.cos ((3/2) * Real.log 10))
      (1/10 : ℝ) (1/10 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb10 : (153/5000 : ℝ) ≤ J10 ∧ J10 ≤ (309/10000 : ℝ) := by
    rw [hJ10]
    have hp := p_bounds_10_0
    have hc := sin_bounds_10
    have hc' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(1 : ℝ))) (Real.sin ((3/2) * Real.log 10))
      (1/10 : ℝ) (1/10 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hRb1.1, hRb2.1, hRb3.1, hRb4.1, hRb5.1, hRb6.1, hRb7.1, hRb8.1, hRb9.1, hRb10.1]
  · linarith only [hRb1.2, hRb2.2, hRb3.2, hRb4.2, hRb5.2, hRb6.2, hRb7.2, hRb8.2, hRb9.2, hRb10.2]
  · clear hRb1 hRb2 hRb3 hRb4 hRb5 hRb6 hRb7 hRb8 hRb9 hRb10
    linarith only [hJb1.1, hJb2.1, hJb3.1, hJb4.1, hJb5.1, hJb6.1, hJb7.1, hJb8.1, hJb9.1, hJb10.1]
  · linarith only [hJb1.2, hJb2.2, hJb3.2, hJb4.2, hJb5.2, hJb6.2, hJb7.2, hJb8.2, hJb9.2, hJb10.2]

set_option maxHeartbeats 400000 in
private lemma are_aim_1 :
    (4073/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ≤ (103/250 : ℝ) ∧
    (-11151/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ≤ (-11107/10000 : ℝ) := by
  have hSre := sum_re_eq 1
  have hSim := sum_im_eq 1
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have eSre : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log n)))
      = ((1:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 1)) + ((2:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 2)) + ((3:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 3)) + ((4:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 4)) + ((5:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 5)) + ((6:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 6)) + ((7:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 7)) + ((8:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 8)) + ((9:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 9)) + ((10:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 10)) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have eSim : (∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log n))))
      = (-((1:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 1))) + (-((2:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 2))) + (-((3:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 3))) + (-((4:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 4))) + (-((5:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 5))) + (-((6:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 6))) + (-((7:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 7))) + (-((8:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 8))) + (-((9:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 9))) + (-((10:ℝ)^(-(1 + ((1:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 10))) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have hexpK : ((1 + ((1:ℕ):ℝ)/20) : ℝ) = (21/20 : ℝ) := by norm_num
  rw [hSre, eSre, hSim, eSim]
  simp only [hexpK]
  clear hSre hSim eSre eSim hIcc hexpK
  set R1 : ℝ := ((1:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 1)) with hR1
  set R2 : ℝ := ((2:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 2)) with hR2
  set R3 : ℝ := ((3:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 3)) with hR3
  set R4 : ℝ := ((4:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 4)) with hR4
  set R5 : ℝ := ((5:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 5)) with hR5
  set R6 : ℝ := ((6:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 6)) with hR6
  set R7 : ℝ := ((7:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 7)) with hR7
  set R8 : ℝ := ((8:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 8)) with hR8
  set R9 : ℝ := ((9:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 9)) with hR9
  set R10 : ℝ := ((10:ℝ)^(-(21/20 : ℝ)) * Real.cos ((3/2) * Real.log 10)) with hR10
  set J1 : ℝ := (-((1:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 1))) with hJ1
  set J2 : ℝ := (-((2:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 2))) with hJ2
  set J3 : ℝ := (-((3:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 3))) with hJ3
  set J4 : ℝ := (-((4:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 4))) with hJ4
  set J5 : ℝ := (-((5:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 5))) with hJ5
  set J6 : ℝ := (-((6:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 6))) with hJ6
  set J7 : ℝ := (-((7:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 7))) with hJ7
  set J8 : ℝ := (-((8:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 8))) with hJ8
  set J9 : ℝ := (-((9:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 9))) with hJ9
  set J10 : ℝ := (-((10:ℝ)^(-(21/20 : ℝ)) * Real.sin ((3/2) * Real.log 10))) with hJ10
  have hRb1 : (1:ℝ) ≤ R1 ∧ R1 ≤ 1 := by rw [hR1]; simp [Real.log_one]
  have hJb1 : (0:ℝ) ≤ J1 ∧ J1 ≤ 0 := by rw [hJ1]; simp [Real.log_one]
  have hRb2 : (2441/10000 : ℝ) ≤ R2 ∧ R2 ≤ (2451/10000 : ℝ) := by
    rw [hR2]
    have hp := p_bounds_2_1
    have hc := cos_bounds_2
    have hc' : (505479/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 2) ∧
        Real.cos ((3/2) * Real.log 2) ≤ (507479/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 2))
      (60371/125000 : ℝ) (482969/1000000 : ℝ) (505479/1000000 : ℝ) (507479/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb2 : (-417/1000 : ℝ) ≤ J2 ∧ J2 ≤ (-4159/10000 : ℝ) := by
    rw [hJ2]
    have hp := p_bounds_2_1
    have hc := sin_bounds_2
    have hc' : (215313/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 2) ∧
        Real.sin ((3/2) * Real.log 2) ≤ (215813/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 2))
      (60371/125000 : ℝ) (482969/1000000 : ℝ) (215313/250000 : ℝ) (215813/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb3 : (-247/10000 : ℝ) ≤ R3 ∧ R3 ≤ (-239/10000 : ℝ) := by
    rw [hR3]
    have hp := p_bounds_3_1
    have hc := cos_bounds_3
    have hc' : (-78027/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 3) ∧
        Real.cos ((3/2) * Real.log 3) ≤ (-76027/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((3:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 3))
      (78879/250000 : ℝ) (315517/1000000 : ℝ) (-78027/1000000 : ℝ) (-76027/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb3 : (-3149/10000 : ℝ) ≤ J3 ∧ J3 ≤ (-1571/5000 : ℝ) := by
    rw [hJ3]
    have hp := p_bounds_3_1
    have hc := sin_bounds_3
    have hc' : (996029/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 3) ∧
        Real.sin ((3/2) * Real.log 3) ≤ (998029/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((3:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 3))
      (78879/250000 : ℝ) (315517/1000000 : ℝ) (996029/1000000 : ℝ) (998029/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb4 : (-1139/10000 : ℝ) ≤ R4 ∧ R4 ≤ (-1133/10000 : ℝ) := by
    rw [hR4]
    have hp := p_bounds_4_1
    have hc := cos_bounds_4
    have hc' : (-243979/500000 : ℝ) ≤ Real.cos ((3/2) * Real.log 4) ∧
        Real.cos ((3/2) * Real.log 4) ≤ (-242979/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((4:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 4))
      (116629/500000 : ℝ) (233259/1000000 : ℝ) (-243979/500000 : ℝ) (-242979/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb4 : (-51/250 : ℝ) ≤ J4 ∧ J4 ≤ (-407/2000 : ℝ) := by
    rw [hJ4]
    have hp := p_bounds_4_1
    have hc := sin_bounds_4
    have hc' : (34897/40000 : ℝ) ≤ Real.sin ((3/2) * Real.log 4) ∧
        Real.sin ((3/2) * Real.log 4) ≤ (34977/40000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((4:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 4))
      (116629/500000 : ℝ) (233259/1000000 : ℝ) (34897/40000 : ℝ) (34977/40000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb5 : (-1381/10000 : ℝ) ≤ R5 ∧ R5 ≤ (-86/625 : ℝ) := by
    rw [hR5]
    have hp := p_bounds_5_1
    have hc := cos_bounds_5
    have hc' : (-186961/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 5) ∧
        Real.cos ((3/2) * Real.log 5) ≤ (-186461/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((5:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 5))
      (23067/125000 : ℝ) (184537/1000000 : ℝ) (-186961/250000 : ℝ) (-186461/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb5 : (-123/1000 : ℝ) ≤ J5 ∧ J5 ≤ (-49/400 : ℝ) := by
    rw [hJ5]
    have hp := p_bounds_5_1
    have hc := sin_bounds_5
    have hc' : (663999/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 5) ∧
        Real.sin ((3/2) * Real.log 5) ≤ (665999/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((5:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 5))
      (23067/125000 : ℝ) (184537/1000000 : ℝ) (663999/1000000 : ℝ) (665999/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb6 : (-343/2500 : ℝ) ≤ R6 ∧ R6 ≤ (-1367/10000 : ℝ) := by
    rw [hR6]
    have hp := p_bounds_6_1
    have hc := cos_bounds_6
    have hc' : (-899703/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 6) ∧
        Real.cos ((3/2) * Real.log 6) ≤ (-897703/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((6:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 6))
      (2381/15625 : ℝ) (30477/200000 : ℝ) (-899703/1000000 : ℝ) (-897703/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb6 : (-67/1000 : ℝ) ≤ J6 ∧ J6 ≤ (-333/5000 : ℝ) := by
    rw [hJ6]
    have hp := p_bounds_6_1
    have hc := sin_bounds_6
    have hc' : (437557/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 6) ∧
        Real.sin ((3/2) * Real.log 6) ≤ (439557/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((6:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 6))
      (2381/15625 : ℝ) (30477/200000 : ℝ) (437557/1000000 : ℝ) (439557/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb7 : (-633/5000 : ℝ) ≤ R7 ∧ R7 ≤ (-631/5000 : ℝ) := by
    rw [hR7]
    have hp := p_bounds_7_1
    have hc := cos_bounds_7
    have hc' : (-244071/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 7) ∧
        Real.cos ((3/2) * Real.log 7) ≤ (-243571/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((7:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 7))
      (32403/250000 : ℝ) (129613/1000000 : ℝ) (-244071/250000 : ℝ) (-243571/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb7 : (-18/625 : ℝ) ≤ J7 ∧ J7 ≤ (-57/2000 : ℝ) := by
    rw [hJ7]
    have hp := p_bounds_7_1
    have hc := sin_bounds_7
    have hc' : (109977/500000 : ℝ) ≤ Real.sin ((3/2) * Real.log 7) ∧
        Real.sin ((3/2) * Real.log 7) ≤ (110977/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((7:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 7))
      (32403/250000 : ℝ) (129613/1000000 : ℝ) (109977/500000 : ℝ) (110977/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb8 : (-141/1250 : ℝ) ≤ R8 ∧ R8 ≤ (-9/80 : ℝ) := by
    rw [hR8]
    have hp := p_bounds_8_1
    have hc := cos_bounds_8
    have hc' : (-1000747/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 8) ∧
        Real.cos ((3/2) * Real.log 8) ≤ (-998747/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((8:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 8))
      (7041/62500 : ℝ) (112657/1000000 : ℝ) (-1000747/1000000 : ℝ) (-998747/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb8 : (-27/10000 : ℝ) ≤ J8 ∧ J8 ≤ (-3/1250 : ℝ) := by
    rw [hJ8]
    have hp := p_bounds_8_1
    have hc := sin_bounds_8
    have hc' : (2149/100000 : ℝ) ≤ Real.sin ((3/2) * Real.log 8) ∧
        Real.sin ((3/2) * Real.log 8) ≤ (2349/100000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((8:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 8))
      (7041/62500 : ℝ) (112657/1000000 : ℝ) (2149/100000 : ℝ) (2349/100000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb9 : (-197/2000 : ℝ) ≤ R9 ∧ R9 ≤ (-491/5000 : ℝ) := by
    rw [hR9]
    have hp := p_bounds_9_1
    have hc := cos_bounds_9
    have hc' : (-989133/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 9) ∧
        Real.cos ((3/2) * Real.log 9) ≤ (-987133/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 9))
      (1991/20000 : ℝ) (99551/1000000 : ℝ) (-989133/1000000 : ℝ) (-987133/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb9 : (151/10000 : ℝ) ≤ J9 ∧ J9 ≤ (77/5000 : ℝ) := by
    rw [hJ9]
    have hp := p_bounds_9_1
    have hc := sin_bounds_9
    have hc' : (-154599/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 9) ∧
        Real.sin ((3/2) * Real.log 9) ≤ (-152599/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 9))
      (1991/20000 : ℝ) (99551/1000000 : ℝ) (-154599/1000000 : ℝ) (-152599/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb10 : (-17/200 : ℝ) ≤ R10 ∧ R10 ≤ (-847/10000 : ℝ) := by
    rw [hR10]
    have hp := p_bounds_10_1
    have hc := cos_bounds_10
    have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(21/20 : ℝ))) (Real.cos ((3/2) * Real.log 10))
      (713/8000 : ℝ) (44563/500000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb10 : (17/625 : ℝ) ≤ J10 ∧ J10 ≤ (11/400 : ℝ) := by
    rw [hJ10]
    have hp := p_bounds_10_1
    have hc := sin_bounds_10
    have hc' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(21/20 : ℝ))) (Real.sin ((3/2) * Real.log 10))
      (713/8000 : ℝ) (44563/500000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hRb1.1, hRb2.1, hRb3.1, hRb4.1, hRb5.1, hRb6.1, hRb7.1, hRb8.1, hRb9.1, hRb10.1]
  · linarith only [hRb1.2, hRb2.2, hRb3.2, hRb4.2, hRb5.2, hRb6.2, hRb7.2, hRb8.2, hRb9.2, hRb10.2]
  · clear hRb1 hRb2 hRb3 hRb4 hRb5 hRb6 hRb7 hRb8 hRb9 hRb10
    linarith only [hJb1.1, hJb2.1, hJb3.1, hJb4.1, hJb5.1, hJb6.1, hJb7.1, hJb8.1, hJb9.1, hJb10.1]
  · linarith only [hJb1.2, hJb2.2, hJb3.2, hJb4.2, hJb5.2, hJb6.2, hJb7.2, hJb8.2, hJb9.2, hJb10.2]

set_option maxHeartbeats 400000 in
private lemma are_aim_2 :
    (591/1250 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ≤ (4771/10000 : ℝ) ∧
    (-10567/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ≤ (-2631/2500 : ℝ) := by
  have hSre := sum_re_eq 2
  have hSim := sum_im_eq 2
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have eSre : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log n)))
      = ((1:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 1)) + ((2:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 2)) + ((3:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 3)) + ((4:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 4)) + ((5:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 5)) + ((6:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 6)) + ((7:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 7)) + ((8:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 8)) + ((9:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 9)) + ((10:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 10)) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have eSim : (∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log n))))
      = (-((1:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 1))) + (-((2:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 2))) + (-((3:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 3))) + (-((4:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 4))) + (-((5:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 5))) + (-((6:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 6))) + (-((7:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 7))) + (-((8:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 8))) + (-((9:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 9))) + (-((10:ℝ)^(-(1 + ((2:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 10))) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have hexpK : ((1 + ((2:ℕ):ℝ)/20) : ℝ) = (11/10 : ℝ) := by norm_num
  rw [hSre, eSre, hSim, eSim]
  simp only [hexpK]
  clear hSre hSim eSre eSim hIcc hexpK
  set R1 : ℝ := ((1:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 1)) with hR1
  set R2 : ℝ := ((2:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 2)) with hR2
  set R3 : ℝ := ((3:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 3)) with hR3
  set R4 : ℝ := ((4:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 4)) with hR4
  set R5 : ℝ := ((5:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 5)) with hR5
  set R6 : ℝ := ((6:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 6)) with hR6
  set R7 : ℝ := ((7:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 7)) with hR7
  set R8 : ℝ := ((8:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 8)) with hR8
  set R9 : ℝ := ((9:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 9)) with hR9
  set R10 : ℝ := ((10:ℝ)^(-(11/10 : ℝ)) * Real.cos ((3/2) * Real.log 10)) with hR10
  set J1 : ℝ := (-((1:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 1))) with hJ1
  set J2 : ℝ := (-((2:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 2))) with hJ2
  set J3 : ℝ := (-((3:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 3))) with hJ3
  set J4 : ℝ := (-((4:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 4))) with hJ4
  set J5 : ℝ := (-((5:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 5))) with hJ5
  set J6 : ℝ := (-((6:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 6))) with hJ6
  set J7 : ℝ := (-((7:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 7))) with hJ7
  set J8 : ℝ := (-((8:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 8))) with hJ8
  set J9 : ℝ := (-((9:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 9))) with hJ9
  set J10 : ℝ := (-((10:ℝ)^(-(11/10 : ℝ)) * Real.sin ((3/2) * Real.log 10))) with hJ10
  have hRb1 : (1:ℝ) ≤ R1 ∧ R1 ≤ 1 := by rw [hR1]; simp [Real.log_one]
  have hJb1 : (0:ℝ) ≤ J1 ∧ J1 ≤ 0 := by rw [hJ1]; simp [Real.log_one]
  have hRb2 : (1179/5000 : ℝ) ≤ R2 ∧ R2 ≤ (148/625 : ℝ) := by
    rw [hR2]
    have hp := p_bounds_2_2
    have hc := cos_bounds_2
    have hc' : (505479/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 2) ∧
        Real.cos ((3/2) * Real.log 2) ≤ (507479/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 2))
      (116629/250000 : ℝ) (466517/1000000 : ℝ) (505479/1000000 : ℝ) (507479/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb2 : (-1007/2500 : ℝ) ≤ J2 ∧ J2 ≤ (-4017/10000 : ℝ) := by
    rw [hJ2]
    have hp := p_bounds_2_2
    have hc := sin_bounds_2
    have hc' : (215313/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 2) ∧
        Real.sin ((3/2) * Real.log 2) ≤ (215813/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 2))
      (116629/250000 : ℝ) (466517/1000000 : ℝ) (215313/250000 : ℝ) (215813/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb3 : (-117/5000 : ℝ) ≤ R3 ∧ R3 ≤ (-227/10000 : ℝ) := by
    rw [hR3]
    have hp := p_bounds_3_2
    have hc := cos_bounds_3
    have hc' : (-78027/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 3) ∧
        Real.cos ((3/2) * Real.log 3) ≤ (-76027/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((3:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 3))
      (74663/250000 : ℝ) (298653/1000000 : ℝ) (-78027/1000000 : ℝ) (-76027/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb3 : (-2981/10000 : ℝ) ≤ J3 ∧ J3 ≤ (-1487/5000 : ℝ) := by
    rw [hJ3]
    have hp := p_bounds_3_2
    have hc := sin_bounds_3
    have hc' : (996029/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 3) ∧
        Real.sin ((3/2) * Real.log 3) ≤ (998029/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((3:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 3))
      (74663/250000 : ℝ) (298653/1000000 : ℝ) (996029/1000000 : ℝ) (998029/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb4 : (-531/5000 : ℝ) ≤ R4 ∧ R4 ≤ (-1057/10000 : ℝ) := by
    rw [hR4]
    have hp := p_bounds_4_2
    have hc := cos_bounds_4
    have hc' : (-243979/500000 : ℝ) ≤ Real.cos ((3/2) * Real.log 4) ∧
        Real.cos ((3/2) * Real.log 4) ≤ (-242979/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((4:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 4))
      (217637/1000000 : ℝ) (108819/500000 : ℝ) (-243979/500000 : ℝ) (-242979/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb4 : (-119/625 : ℝ) ≤ J4 ∧ J4 ≤ (-949/5000 : ℝ) := by
    rw [hJ4]
    have hp := p_bounds_4_2
    have hc := sin_bounds_4
    have hc' : (34897/40000 : ℝ) ≤ Real.sin ((3/2) * Real.log 4) ∧
        Real.sin ((3/2) * Real.log 4) ≤ (34977/40000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((4:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 4))
      (217637/1000000 : ℝ) (108819/500000 : ℝ) (34897/40000 : ℝ) (34977/40000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb5 : (-637/5000 : ℝ) ≤ R5 ∧ R5 ≤ (-1269/10000 : ℝ) := by
    rw [hR5]
    have hp := p_bounds_5_2
    have hc := cos_bounds_5
    have hc' : (-186961/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 5) ∧
        Real.cos ((3/2) * Real.log 5) ≤ (-186461/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((5:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 5))
      (170267/1000000 : ℝ) (170269/1000000 : ℝ) (-186961/250000 : ℝ) (-186461/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb5 : (-567/5000 : ℝ) ≤ J5 ∧ J5 ≤ (-113/1000 : ℝ) := by
    rw [hJ5]
    have hp := p_bounds_5_2
    have hc := sin_bounds_5
    have hc' : (663999/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 5) ∧
        Real.sin ((3/2) * Real.log 5) ≤ (665999/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((5:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 5))
      (170267/1000000 : ℝ) (170269/1000000 : ℝ) (663999/1000000 : ℝ) (665999/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb6 : (-627/5000 : ℝ) ≤ R6 ∧ R6 ≤ (-1/8 : ℝ) := by
    rw [hR6]
    have hp := p_bounds_6_2
    have hc := cos_bounds_6
    have hc' : (-899703/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 6) ∧
        Real.cos ((3/2) * Real.log 6) ≤ (-897703/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((6:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 6))
      (69663/500000 : ℝ) (139327/1000000 : ℝ) (-899703/1000000 : ℝ) (-897703/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb6 : (-613/10000 : ℝ) ≤ J6 ∧ J6 ≤ (-609/10000 : ℝ) := by
    rw [hJ6]
    have hp := p_bounds_6_2
    have hc := sin_bounds_6
    have hc' : (437557/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 6) ∧
        Real.sin ((3/2) * Real.log 6) ≤ (439557/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((6:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 6))
      (69663/500000 : ℝ) (139327/1000000 : ℝ) (437557/1000000 : ℝ) (439557/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb7 : (-1149/10000 : ℝ) ≤ R7 ∧ R7 ≤ (-229/2000 : ℝ) := by
    rw [hR7]
    have hp := p_bounds_7_2
    have hc := cos_bounds_7
    have hc' : (-244071/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 7) ∧
        Real.cos ((3/2) * Real.log 7) ≤ (-243571/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((7:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 7))
      (23519/200000 : ℝ) (29399/250000 : ℝ) (-244071/250000 : ℝ) (-243571/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb7 : (-131/5000 : ℝ) ≤ J7 ∧ J7 ≤ (-129/5000 : ℝ) := by
    rw [hJ7]
    have hp := p_bounds_7_2
    have hc := sin_bounds_7
    have hc' : (109977/500000 : ℝ) ≤ Real.sin ((3/2) * Real.log 7) ∧
        Real.sin ((3/2) * Real.log 7) ≤ (110977/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((7:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 7))
      (23519/200000 : ℝ) (29399/250000 : ℝ) (109977/500000 : ℝ) (110977/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb8 : (-1017/10000 : ℝ) ≤ R8 ∧ R8 ≤ (-507/5000 : ℝ) := by
    rw [hR8]
    have hp := p_bounds_8_2
    have hc := cos_bounds_8
    have hc' : (-1000747/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 8) ∧
        Real.cos ((3/2) * Real.log 8) ≤ (-998747/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((8:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 8))
      (101531/1000000 : ℝ) (25383/250000 : ℝ) (-1000747/1000000 : ℝ) (-998747/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb8 : (-3/1250 : ℝ) ≤ J8 ∧ J8 ≤ (-21/10000 : ℝ) := by
    rw [hJ8]
    have hp := p_bounds_8_2
    have hc := sin_bounds_8
    have hc' : (2149/100000 : ℝ) ≤ Real.sin ((3/2) * Real.log 8) ∧
        Real.sin ((3/2) * Real.log 8) ≤ (2349/100000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((8:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 8))
      (101531/1000000 : ℝ) (25383/250000 : ℝ) (2149/100000 : ℝ) (2349/100000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb9 : (-883/10000 : ℝ) ≤ R9 ∧ R9 ≤ (-11/125 : ℝ) := by
    rw [hR9]
    have hp := p_bounds_9_2
    have hc := cos_bounds_9
    have hc' : (-989133/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 9) ∧
        Real.cos ((3/2) * Real.log 9) ≤ (-987133/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 9))
      (89193/1000000 : ℝ) (44597/500000 : ℝ) (-989133/1000000 : ℝ) (-987133/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb9 : (17/1250 : ℝ) ≤ J9 ∧ J9 ≤ (69/5000 : ℝ) := by
    rw [hJ9]
    have hp := p_bounds_9_2
    have hc := sin_bounds_9
    have hc' : (-154599/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 9) ∧
        Real.sin ((3/2) * Real.log 9) ≤ (-152599/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 9))
      (89193/1000000 : ℝ) (44597/500000 : ℝ) (-154599/1000000 : ℝ) (-152599/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb10 : (-757/10000 : ℝ) ≤ R10 ∧ R10 ≤ (-151/2000 : ℝ) := by
    rw [hR10]
    have hp := p_bounds_10_2
    have hc := cos_bounds_10
    have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(11/10 : ℝ))) (Real.cos ((3/2) * Real.log 10))
      (9929/125000 : ℝ) (79433/1000000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb10 : (243/10000 : ℝ) ≤ J10 ∧ J10 ≤ (49/2000 : ℝ) := by
    rw [hJ10]
    have hp := p_bounds_10_2
    have hc := sin_bounds_10
    have hc' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(11/10 : ℝ))) (Real.sin ((3/2) * Real.log 10))
      (9929/125000 : ℝ) (79433/1000000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hRb1.1, hRb2.1, hRb3.1, hRb4.1, hRb5.1, hRb6.1, hRb7.1, hRb8.1, hRb9.1, hRb10.1]
  · linarith only [hRb1.2, hRb2.2, hRb3.2, hRb4.2, hRb5.2, hRb6.2, hRb7.2, hRb8.2, hRb9.2, hRb10.2]
  · clear hRb1 hRb2 hRb3 hRb4 hRb5 hRb6 hRb7 hRb8 hRb9 hRb10
    linarith only [hJb1.1, hJb2.1, hJb3.1, hJb4.1, hJb5.1, hJb6.1, hJb7.1, hJb8.1, hJb9.1, hJb10.1]
  · linarith only [hJb1.2, hJb2.2, hJb3.2, hJb4.2, hJb5.2, hJb6.2, hJb7.2, hJb8.2, hJb9.2, hJb10.2]

set_option maxHeartbeats 400000 in
private lemma are_aim_3 :
    (5319/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ≤ (67/125 : ℝ) ∧
    (-5009/5000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ≤ (-9977/10000 : ℝ) := by
  have hSre := sum_re_eq 3
  have hSim := sum_im_eq 3
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have eSre : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log n)))
      = ((1:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 1)) + ((2:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 2)) + ((3:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 3)) + ((4:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 4)) + ((5:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 5)) + ((6:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 6)) + ((7:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 7)) + ((8:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 8)) + ((9:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 9)) + ((10:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 10)) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have eSim : (∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log n))))
      = (-((1:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 1))) + (-((2:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 2))) + (-((3:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 3))) + (-((4:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 4))) + (-((5:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 5))) + (-((6:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 6))) + (-((7:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 7))) + (-((8:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 8))) + (-((9:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 9))) + (-((10:ℝ)^(-(1 + ((3:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 10))) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have hexpK : ((1 + ((3:ℕ):ℝ)/20) : ℝ) = (23/20 : ℝ) := by norm_num
  rw [hSre, eSre, hSim, eSim]
  simp only [hexpK]
  clear hSre hSim eSre eSim hIcc hexpK
  set R1 : ℝ := ((1:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 1)) with hR1
  set R2 : ℝ := ((2:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 2)) with hR2
  set R3 : ℝ := ((3:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 3)) with hR3
  set R4 : ℝ := ((4:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 4)) with hR4
  set R5 : ℝ := ((5:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 5)) with hR5
  set R6 : ℝ := ((6:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 6)) with hR6
  set R7 : ℝ := ((7:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 7)) with hR7
  set R8 : ℝ := ((8:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 8)) with hR8
  set R9 : ℝ := ((9:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 9)) with hR9
  set R10 : ℝ := ((10:ℝ)^(-(23/20 : ℝ)) * Real.cos ((3/2) * Real.log 10)) with hR10
  set J1 : ℝ := (-((1:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 1))) with hJ1
  set J2 : ℝ := (-((2:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 2))) with hJ2
  set J3 : ℝ := (-((3:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 3))) with hJ3
  set J4 : ℝ := (-((4:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 4))) with hJ4
  set J5 : ℝ := (-((5:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 5))) with hJ5
  set J6 : ℝ := (-((6:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 6))) with hJ6
  set J7 : ℝ := (-((7:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 7))) with hJ7
  set J8 : ℝ := (-((8:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 8))) with hJ8
  set J9 : ℝ := (-((9:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 9))) with hJ9
  set J10 : ℝ := (-((10:ℝ)^(-(23/20 : ℝ)) * Real.sin ((3/2) * Real.log 10))) with hJ10
  have hRb1 : (1:ℝ) ≤ R1 ∧ R1 ≤ 1 := by rw [hR1]; simp [Real.log_one]
  have hJb1 : (0:ℝ) ≤ J1 ∧ J1 ≤ 0 := by rw [hJ1]; simp [Real.log_one]
  have hRb2 : (2277/10000 : ℝ) ≤ R2 ∧ R2 ≤ (2287/10000 : ℝ) := by
    rw [hR2]
    have hp := p_bounds_2_3
    have hc := cos_bounds_2
    have hc' : (505479/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 2) ∧
        Real.cos ((3/2) * Real.log 2) ≤ (507479/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 2))
      (7041/15625 : ℝ) (225313/500000 : ℝ) (505479/1000000 : ℝ) (507479/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb2 : (-3891/10000 : ℝ) ≤ J2 ∧ J2 ≤ (-3881/10000 : ℝ) := by
    rw [hJ2]
    have hp := p_bounds_2_3
    have hc := sin_bounds_2
    have hc' : (215313/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 2) ∧
        Real.sin ((3/2) * Real.log 2) ≤ (215813/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 2))
      (7041/15625 : ℝ) (225313/500000 : ℝ) (215313/250000 : ℝ) (215813/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb3 : (-221/10000 : ℝ) ≤ R3 ∧ R3 ≤ (-107/5000 : ℝ) := by
    rw [hR3]
    have hp := p_bounds_3_3
    have hc := cos_bounds_3
    have hc' : (-78027/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 3) ∧
        Real.cos ((3/2) * Real.log 3) ≤ (-76027/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((3:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 3))
      (282689/1000000 : ℝ) (282691/1000000 : ℝ) (-78027/1000000 : ℝ) (-76027/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb3 : (-1411/5000 : ℝ) ≤ J3 ∧ J3 ≤ (-563/2000 : ℝ) := by
    rw [hJ3]
    have hp := p_bounds_3_3
    have hc := sin_bounds_3
    have hc' : (996029/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 3) ∧
        Real.sin ((3/2) * Real.log 3) ≤ (998029/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((3:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 3))
      (282689/1000000 : ℝ) (282691/1000000 : ℝ) (996029/1000000 : ℝ) (998029/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb4 : (-991/10000 : ℝ) ≤ R4 ∧ R4 ≤ (-493/5000 : ℝ) := by
    rw [hR4]
    have hp := p_bounds_4_3
    have hc := cos_bounds_4
    have hc' : (-243979/500000 : ℝ) ≤ Real.cos ((3/2) * Real.log 4) ∧
        Real.cos ((3/2) * Real.log 4) ≤ (-242979/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((4:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 4))
      (101531/500000 : ℝ) (25383/125000 : ℝ) (-243979/500000 : ℝ) (-242979/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb4 : (-111/625 : ℝ) ≤ J4 ∧ J4 ≤ (-1771/10000 : ℝ) := by
    rw [hJ4]
    have hp := p_bounds_4_3
    have hc := sin_bounds_4
    have hc' : (34897/40000 : ℝ) ≤ Real.sin ((3/2) * Real.log 4) ∧
        Real.sin ((3/2) * Real.log 4) ≤ (34977/40000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((4:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 4))
      (101531/500000 : ℝ) (25383/125000 : ℝ) (34897/40000 : ℝ) (34977/40000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb5 : (-47/400 : ℝ) ≤ R5 ∧ R5 ≤ (-1171/10000 : ℝ) := by
    rw [hR5]
    have hp := p_bounds_5_3
    have hc := cos_bounds_5
    have hc' : (-186961/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 5) ∧
        Real.cos ((3/2) * Real.log 5) ≤ (-186461/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((5:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 5))
      (78551/500000 : ℝ) (9819/62500 : ℝ) (-186961/250000 : ℝ) (-186461/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb5 : (-1047/10000 : ℝ) ≤ J5 ∧ J5 ≤ (-1043/10000 : ℝ) := by
    rw [hJ5]
    have hp := p_bounds_5_3
    have hc := sin_bounds_5
    have hc' : (663999/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 5) ∧
        Real.sin ((3/2) * Real.log 5) ≤ (665999/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((5:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 5))
      (78551/500000 : ℝ) (9819/62500 : ℝ) (663999/1000000 : ℝ) (665999/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb6 : (-1147/10000 : ℝ) ≤ R6 ∧ R6 ≤ (-1143/10000 : ℝ) := by
    rw [hR6]
    have hp := p_bounds_6_3
    have hc := cos_bounds_6
    have hc' : (-899703/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 6) ∧
        Real.cos ((3/2) * Real.log 6) ≤ (-897703/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((6:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 6))
      (127387/1000000 : ℝ) (31847/250000 : ℝ) (-899703/1000000 : ℝ) (-897703/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb6 : (-7/125 : ℝ) ≤ J6 ∧ J6 ≤ (-557/10000 : ℝ) := by
    rw [hJ6]
    have hp := p_bounds_6_3
    have hc := sin_bounds_6
    have hc' : (437557/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 6) ∧
        Real.sin ((3/2) * Real.log 6) ≤ (439557/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((6:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 6))
      (127387/1000000 : ℝ) (31847/250000 : ℝ) (437557/1000000 : ℝ) (439557/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb7 : (-521/5000 : ℝ) ≤ R7 ∧ R7 ≤ (-1039/10000 : ℝ) := by
    rw [hR7]
    have hp := p_bounds_7_3
    have hc := cos_bounds_7
    have hc' : (-244071/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 7) ∧
        Real.cos ((3/2) * Real.log 7) ≤ (-243571/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((7:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 7))
      (106693/1000000 : ℝ) (53347/500000 : ℝ) (-244071/250000 : ℝ) (-243571/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb7 : (-237/10000 : ℝ) ≤ J7 ∧ J7 ≤ (-117/5000 : ℝ) := by
    rw [hJ7]
    have hp := p_bounds_7_3
    have hc := sin_bounds_7
    have hc' : (109977/500000 : ℝ) ≤ Real.sin ((3/2) * Real.log 7) ∧
        Real.sin ((3/2) * Real.log 7) ≤ (110977/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((7:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 7))
      (106693/1000000 : ℝ) (53347/500000 : ℝ) (109977/500000 : ℝ) (110977/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb8 : (-229/2500 : ℝ) ≤ R8 ∧ R8 ≤ (-913/10000 : ℝ) := by
    rw [hR8]
    have hp := p_bounds_8_3
    have hc := cos_bounds_8
    have hc' : (-1000747/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 8) ∧
        Real.cos ((3/2) * Real.log 8) ≤ (-998747/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((8:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 8))
      (18301/200000 : ℝ) (45753/500000 : ℝ) (-1000747/1000000 : ℝ) (-998747/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb8 : (-11/5000 : ℝ) ≤ J8 ∧ J8 ≤ (-19/10000 : ℝ) := by
    rw [hJ8]
    have hp := p_bounds_8_3
    have hc := sin_bounds_8
    have hc' : (2149/100000 : ℝ) ≤ Real.sin ((3/2) * Real.log 8) ∧
        Real.sin ((3/2) * Real.log 8) ≤ (2349/100000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((8:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 8))
      (18301/200000 : ℝ) (45753/500000 : ℝ) (2149/100000 : ℝ) (2349/100000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb9 : (-791/10000 : ℝ) ≤ R9 ∧ R9 ≤ (-197/2500 : ℝ) := by
    rw [hR9]
    have hp := p_bounds_9_3
    have hc := cos_bounds_9
    have hc' : (-989133/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 9) ∧
        Real.cos ((3/2) * Real.log 9) ≤ (-987133/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 9))
      (79913/1000000 : ℝ) (39957/500000 : ℝ) (-989133/1000000 : ℝ) (-987133/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb9 : (121/10000 : ℝ) ≤ J9 ∧ J9 ≤ (31/2500 : ℝ) := by
    rw [hJ9]
    have hp := p_bounds_9_3
    have hc := sin_bounds_9
    have hc' : (-154599/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 9) ∧
        Real.sin ((3/2) * Real.log 9) ≤ (-152599/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 9))
      (79913/1000000 : ℝ) (39957/500000 : ℝ) (-154599/1000000 : ℝ) (-152599/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb10 : (-27/400 : ℝ) ≤ R10 ∧ R10 ≤ (-673/10000 : ℝ) := by
    rw [hR10]
    have hp := p_bounds_10_3
    have hc := cos_bounds_10
    have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(23/20 : ℝ))) (Real.cos ((3/2) * Real.log 10))
      (35397/500000 : ℝ) (14159/200000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb10 : (27/1250 : ℝ) ≤ J10 ∧ J10 ≤ (219/10000 : ℝ) := by
    rw [hJ10]
    have hp := p_bounds_10_3
    have hc := sin_bounds_10
    have hc' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(23/20 : ℝ))) (Real.sin ((3/2) * Real.log 10))
      (35397/500000 : ℝ) (14159/200000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hRb1.1, hRb2.1, hRb3.1, hRb4.1, hRb5.1, hRb6.1, hRb7.1, hRb8.1, hRb9.1, hRb10.1]
  · linarith only [hRb1.2, hRb2.2, hRb3.2, hRb4.2, hRb5.2, hRb6.2, hRb7.2, hRb8.2, hRb9.2, hRb10.2]
  · clear hRb1 hRb2 hRb3 hRb4 hRb5 hRb6 hRb7 hRb8 hRb9 hRb10
    linarith only [hJb1.1, hJb2.1, hJb3.1, hJb4.1, hJb5.1, hJb6.1, hJb7.1, hJb8.1, hJb9.1, hJb10.1]
  · linarith only [hJb1.2, hJb2.2, hJb3.2, hJb4.2, hJb5.2, hJb6.2, hJb7.2, hJb8.2, hJb9.2, hJb10.2]

set_option maxHeartbeats 400000 in
private lemma are_aim_4 :
    (117/200 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re ≤ (5889/10000 : ℝ) ∧
    (-9497/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ∧
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im ≤ (-9459/10000 : ℝ) := by
  have hSre := sum_re_eq 4
  have hSim := sum_im_eq 4
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have eSre : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log n)))
      = ((1:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 1)) + ((2:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 2)) + ((3:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 3)) + ((4:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 4)) + ((5:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 5)) + ((6:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 6)) + ((7:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 7)) + ((8:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 8)) + ((9:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 9)) + ((10:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.cos ((3/2) * Real.log 10)) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have eSim : (∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log n))))
      = (-((1:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 1))) + (-((2:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 2))) + (-((3:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 3))) + (-((4:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 4))) + (-((5:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 5))) + (-((6:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 6))) + (-((7:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 7))) + (-((8:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 8))) + (-((9:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 9))) + (-((10:ℝ)^(-(1 + ((4:ℕ):ℝ)/20)) * Real.sin ((3/2) * Real.log 10))) := by
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  have hexpK : ((1 + ((4:ℕ):ℝ)/20) : ℝ) = (6/5 : ℝ) := by norm_num
  rw [hSre, eSre, hSim, eSim]
  simp only [hexpK]
  clear hSre hSim eSre eSim hIcc hexpK
  set R1 : ℝ := ((1:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 1)) with hR1
  set R2 : ℝ := ((2:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 2)) with hR2
  set R3 : ℝ := ((3:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 3)) with hR3
  set R4 : ℝ := ((4:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 4)) with hR4
  set R5 : ℝ := ((5:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 5)) with hR5
  set R6 : ℝ := ((6:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 6)) with hR6
  set R7 : ℝ := ((7:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 7)) with hR7
  set R8 : ℝ := ((8:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 8)) with hR8
  set R9 : ℝ := ((9:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 9)) with hR9
  set R10 : ℝ := ((10:ℝ)^(-(6/5 : ℝ)) * Real.cos ((3/2) * Real.log 10)) with hR10
  set J1 : ℝ := (-((1:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 1))) with hJ1
  set J2 : ℝ := (-((2:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 2))) with hJ2
  set J3 : ℝ := (-((3:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 3))) with hJ3
  set J4 : ℝ := (-((4:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 4))) with hJ4
  set J5 : ℝ := (-((5:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 5))) with hJ5
  set J6 : ℝ := (-((6:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 6))) with hJ6
  set J7 : ℝ := (-((7:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 7))) with hJ7
  set J8 : ℝ := (-((8:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 8))) with hJ8
  set J9 : ℝ := (-((9:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 9))) with hJ9
  set J10 : ℝ := (-((10:ℝ)^(-(6/5 : ℝ)) * Real.sin ((3/2) * Real.log 10))) with hJ10
  have hRb1 : (1:ℝ) ≤ R1 ∧ R1 ≤ 1 := by rw [hR1]; simp [Real.log_one]
  have hJb1 : (0:ℝ) ≤ J1 ∧ J1 ≤ 0 := by rw [hJ1]; simp [Real.log_one]
  have hRb2 : (11/50 : ℝ) ≤ R2 ∧ R2 ≤ (2209/10000 : ℝ) := by
    rw [hR2]
    have hp := p_bounds_2_4
    have hc := cos_bounds_2
    have hc' : (505479/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 2) ∧
        Real.cos ((3/2) * Real.log 2) ≤ (507479/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 2))
      (217637/500000 : ℝ) (108819/250000 : ℝ) (505479/1000000 : ℝ) (507479/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb2 : (-1879/5000 : ℝ) ≤ J2 ∧ J2 ≤ (-937/2500 : ℝ) := by
    rw [hJ2]
    have hp := p_bounds_2_4
    have hc := sin_bounds_2
    have hc' : (215313/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 2) ∧
        Real.sin ((3/2) * Real.log 2) ≤ (215813/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((2:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 2))
      (217637/500000 : ℝ) (108819/250000 : ℝ) (215313/250000 : ℝ) (215813/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb3 : (-209/10000 : ℝ) ≤ R3 ∧ R3 ≤ (-203/10000 : ℝ) := by
    rw [hR3]
    have hp := p_bounds_3_4
    have hc := cos_bounds_3
    have hc' : (-78027/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 3) ∧
        Real.cos ((3/2) * Real.log 3) ≤ (-76027/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((3:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 3))
      (13379/50000 : ℝ) (267581/1000000 : ℝ) (-78027/1000000 : ℝ) (-76027/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb3 : (-2671/10000 : ℝ) ≤ J3 ∧ J3 ≤ (-533/2000 : ℝ) := by
    rw [hJ3]
    have hp := p_bounds_3_4
    have hc := sin_bounds_3
    have hc' : (996029/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 3) ∧
        Real.sin ((3/2) * Real.log 3) ≤ (998029/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((3:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 3))
      (13379/50000 : ℝ) (267581/1000000 : ℝ) (996029/1000000 : ℝ) (998029/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb4 : (-37/400 : ℝ) ≤ R4 ∧ R4 ≤ (-23/250 : ℝ) := by
    rw [hR4]
    have hp := p_bounds_4_4
    have hc := cos_bounds_4
    have hc' : (-243979/500000 : ℝ) ≤ Real.cos ((3/2) * Real.log 4) ∧
        Real.cos ((3/2) * Real.log 4) ≤ (-242979/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((4:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 4))
      (23683/125000 : ℝ) (37893/200000 : ℝ) (-243979/500000 : ℝ) (-242979/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb4 : (-1657/10000 : ℝ) ≤ J4 ∧ J4 ≤ (-413/2500 : ℝ) := by
    rw [hJ4]
    have hp := p_bounds_4_4
    have hc := sin_bounds_4
    have hc' : (34897/40000 : ℝ) ≤ Real.sin ((3/2) * Real.log 4) ∧
        Real.sin ((3/2) * Real.log 4) ≤ (34977/40000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((4:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 4))
      (23683/125000 : ℝ) (37893/200000 : ℝ) (34897/40000 : ℝ) (34977/40000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb5 : (-217/2000 : ℝ) ≤ R5 ∧ R5 ≤ (-1081/10000 : ℝ) := by
    rw [hR5]
    have hp := p_bounds_5_4
    have hc := cos_bounds_5
    have hc' : (-186961/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 5) ∧
        Real.cos ((3/2) * Real.log 5) ≤ (-186461/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((5:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 5))
      (28991/200000 : ℝ) (144957/1000000 : ℝ) (-186961/250000 : ℝ) (-186461/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb5 : (-483/5000 : ℝ) ≤ J5 ∧ J5 ≤ (-481/5000 : ℝ) := by
    rw [hJ5]
    have hp := p_bounds_5_4
    have hc := sin_bounds_5
    have hc' : (663999/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 5) ∧
        Real.sin ((3/2) * Real.log 5) ≤ (665999/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((5:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 5))
      (28991/200000 : ℝ) (144957/1000000 : ℝ) (663999/1000000 : ℝ) (665999/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb6 : (-131/1250 : ℝ) ≤ R6 ∧ R6 ≤ (-209/2000 : ℝ) := by
    rw [hR6]
    have hp := p_bounds_6_4
    have hc := cos_bounds_6
    have hc' : (-899703/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 6) ∧
        Real.cos ((3/2) * Real.log 6) ≤ (-897703/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((6:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 6))
      (116471/1000000 : ℝ) (14559/125000 : ℝ) (-899703/1000000 : ℝ) (-897703/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb6 : (-32/625 : ℝ) ≤ J6 ∧ J6 ≤ (-509/10000 : ℝ) := by
    rw [hJ6]
    have hp := p_bounds_6_4
    have hc := sin_bounds_6
    have hc' : (437557/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 6) ∧
        Real.sin ((3/2) * Real.log 6) ≤ (439557/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((6:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 6))
      (116471/1000000 : ℝ) (14559/125000 : ℝ) (437557/1000000 : ℝ) (439557/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb7 : (-473/5000 : ℝ) ≤ R7 ∧ R7 ≤ (-943/10000 : ℝ) := by
    rw [hR7]
    have hp := p_bounds_7_4
    have hc := cos_bounds_7
    have hc' : (-244071/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 7) ∧
        Real.cos ((3/2) * Real.log 7) ≤ (-243571/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((7:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 7))
      (96801/1000000 : ℝ) (48401/500000 : ℝ) (-244071/250000 : ℝ) (-243571/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb7 : (-43/2000 : ℝ) ≤ J7 ∧ J7 ≤ (-53/2500 : ℝ) := by
    rw [hJ7]
    have hp := p_bounds_7_4
    have hc := sin_bounds_7
    have hc' : (109977/500000 : ℝ) ≤ Real.sin ((3/2) * Real.log 7) ∧
        Real.sin ((3/2) * Real.log 7) ≤ (110977/500000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((7:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 7))
      (96801/1000000 : ℝ) (48401/500000 : ℝ) (109977/500000 : ℝ) (110977/500000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb8 : (-413/5000 : ℝ) ≤ R8 ∧ R8 ≤ (-823/10000 : ℝ) := by
    rw [hR8]
    have hp := p_bounds_8_4
    have hc := cos_bounds_8
    have hc' : (-1000747/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 8) ∧
        Real.cos ((3/2) * Real.log 8) ≤ (-998747/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((8:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 8))
      (82469/1000000 : ℝ) (8247/100000 : ℝ) (-1000747/1000000 : ℝ) (-998747/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb8 : (-1/500 : ℝ) ≤ J8 ∧ J8 ≤ (-17/10000 : ℝ) := by
    rw [hJ8]
    have hp := p_bounds_8_4
    have hc := sin_bounds_8
    have hc' : (2149/100000 : ℝ) ≤ Real.sin ((3/2) * Real.log 8) ∧
        Real.sin ((3/2) * Real.log 8) ≤ (2349/100000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_pos ((8:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 8))
      (82469/1000000 : ℝ) (8247/100000 : ℝ) (2149/100000 : ℝ) (2349/100000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb9 : (-709/10000 : ℝ) ≤ R9 ∧ R9 ≤ (-353/5000 : ℝ) := by
    rw [hR9]
    have hp := p_bounds_9_4
    have hc := cos_bounds_9
    have hc' : (-989133/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 9) ∧
        Real.cos ((3/2) * Real.log 9) ≤ (-987133/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 9))
      (71599/1000000 : ℝ) (179/2500 : ℝ) (-989133/1000000 : ℝ) (-987133/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb9 : (109/10000 : ℝ) ≤ J9 ∧ J9 ≤ (111/10000 : ℝ) := by
    rw [hJ9]
    have hp := p_bounds_9_4
    have hc := sin_bounds_9
    have hc' : (-154599/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 9) ∧
        Real.sin ((3/2) * Real.log 9) ≤ (-152599/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((9:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 9))
      (71599/1000000 : ℝ) (179/2500 : ℝ) (-154599/1000000 : ℝ) (-152599/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hRb10 : (-301/5000 : ℝ) ≤ R10 ∧ R10 ≤ (-599/10000 : ℝ) := by
    rw [hR10]
    have hp := p_bounds_10_4
    have hc := cos_bounds_10
    have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(6/5 : ℝ))) (Real.cos ((3/2) * Real.log 10))
      (12619/200000 : ℝ) (7887/125000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hJb10 : (193/10000 : ℝ) ≤ J10 ∧ J10 ≤ (39/2000 : ℝ) := by
    rw [hJ10]
    have hp := p_bounds_10_4
    have hc := sin_bounds_10
    have hc' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hc
      constructor <;> linarith only [h0.1, h0.2]
    have hm := mul_bounds_neg ((10:ℝ)^(-(6/5 : ℝ))) (Real.sin ((3/2) * Real.log 10))
      (12619/200000 : ℝ) (7887/125000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ) hp.1 hp.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hRb1.1, hRb2.1, hRb3.1, hRb4.1, hRb5.1, hRb6.1, hRb7.1, hRb8.1, hRb9.1, hRb10.1]
  · linarith only [hRb1.2, hRb2.2, hRb3.2, hRb4.2, hRb5.2, hRb6.2, hRb7.2, hRb8.2, hRb9.2, hRb10.2]
  · clear hRb1 hRb2 hRb3 hRb4 hRb5 hRb6 hRb7 hRb8 hRb9 hRb10
    linarith only [hJb1.1, hJb2.1, hJb3.1, hJb4.1, hJb5.1, hJb6.1, hJb7.1, hJb8.1, hJb9.1, hJb10.1]
  · linarith only [hJb1.2, hJb2.2, hJb3.2, hJb4.2, hJb5.2, hJb6.2, hJb7.2, hJb8.2, hJb9.2, hJb10.2]


/-- Real part of `n^{(a + y i)}`. -/
private lemma cpow_re (n : ℕ) (hn : 1 ≤ n) (a y : ℝ) :
    ((n:ℂ)^((a:ℂ) + y*Complex.I)).re = (n:ℝ)^a * Real.cos (y * Real.log n) := by
  have hn0 : (n:ℂ) ≠ 0 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    exact_mod_cast h.ne'
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hpos)).symm
  have h1 : (n:ℂ)^((a:ℂ) + y*Complex.I) =
      Complex.exp (((a * Real.log n : ℝ) : ℂ) + ((y * Real.log n : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog]
    congr 1
    push_cast
    ring
  rw [h1, exp_split_re, Real.rpow_def_of_pos hpos]
  ring

/-- Imaginary part of `n^{(a + y i)}`. -/
private lemma cpow_im (n : ℕ) (hn : 1 ≤ n) (a y : ℝ) :
    ((n:ℂ)^((a:ℂ) + y*Complex.I)).im = (n:ℝ)^a * Real.sin (y * Real.log n) := by
  have hn0 : (n:ℂ) ≠ 0 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    exact_mod_cast h.ne'
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hpos)).symm
  have h1 : (n:ℂ)^((a:ℂ) + y*Complex.I) =
      Complex.exp (((a * Real.log n : ℝ) : ℂ) + ((y * Real.log n : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog]
    congr 1
    push_cast
    ring
  rw [h1, exp_split_im, Real.rpow_def_of_pos hpos]
  ring

/-- Real part of `x^{(a + y i)}` for a real base `x > 0`. -/
private lemma cpow_re_real (x : ℝ) (hx : 0 < x) (a y : ℝ) :
    ((x:ℂ)^((a:ℂ) + y*Complex.I)).re = x^a * Real.cos (y * Real.log x) := by
  have hn0 : (x:ℂ) ≠ 0 := by
    have h : x ≠ 0 := ne_of_gt hx
    exact_mod_cast h
  have hlog : Complex.log (x:ℂ) = (Real.log x : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hx)).symm
  have h1 : (x:ℂ)^((a:ℂ) + y*Complex.I) =
      Complex.exp (((a * Real.log x : ℝ) : ℂ) + ((y * Real.log x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog]
    congr 1
    push_cast
    ring
  rw [h1, exp_split_re, Real.rpow_def_of_pos hx]
  ring

/-- Imaginary part of `x^{(a + y i)}` for a real base `x > 0`. -/
private lemma cpow_im_real (x : ℝ) (hx : 0 < x) (a y : ℝ) :
    ((x:ℂ)^((a:ℂ) + y*Complex.I)).im = x^a * Real.sin (y * Real.log x) := by
  have hn0 : (x:ℂ) ≠ 0 := by
    have h : x ≠ 0 := ne_of_gt hx
    exact_mod_cast h
  have hlog : Complex.log (x:ℂ) = (Real.log x : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hx)).symm
  have h1 : (x:ℂ)^((a:ℂ) + y*Complex.I) =
      Complex.exp (((a * Real.log x : ℝ) : ℂ) + ((y * Real.log x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog]
    congr 1
    push_cast
    ring
  rw [h1, exp_split_im, Real.rpow_def_of_pos hx]
  ring

/-- `10^{-k/20} = (10^{-1/20})^k`. -/
private lemma ten_step (k : ℕ) :
    (10:ℝ)^(-((k:ℕ):ℝ)/20) = ((10:ℝ)^(-(1/20 : ℝ)))^k := by
  rw [show (-((k:ℕ):ℝ)/20 : ℝ) = (-(1/20)) * ((k:ℕ):ℝ) by ring]
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10), Real.rpow_natCast]

private lemma c_bounds_0 : (1 : ℝ) ≤ (10:ℝ)^(-((0:ℕ):ℝ)/20) ∧
    (10:ℝ)^(-((0:ℕ):ℝ)/20) ≤ (1 : ℝ) := by
  have hq := q_bounds_10
  rw [ten_step 0]
  constructor
  · have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
    have hm : ((8912507/10000000 : ℝ))^0 ≤ ((10:ℝ)^(-(1/20 : ℝ)))^0 := pow_le_pow_left₀ h0 hq.1 0
    have hp : (1 : ℝ) ≤ ((8912507/10000000 : ℝ))^0 := by norm_num
    linarith only [hm, hp]
  · have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
      have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      linarith only [hq.1, hq0]
    have hm : ((10:ℝ)^(-(1/20 : ℝ)))^0 ≤ ((8912511/10000000 : ℝ))^0 := pow_le_pow_left₀ h0 hq.2 0
    have hp : ((8912511/10000000 : ℝ))^0 ≤ (1 : ℝ) := by norm_num
    linarith only [hm, hp]

private lemma c_bounds_1 : (713/800 : ℝ) ≤ (10:ℝ)^(-((1:ℕ):ℝ)/20) ∧
    (10:ℝ)^(-((1:ℕ):ℝ)/20) ≤ (44563/50000 : ℝ) := by
  have hq := q_bounds_10
  rw [ten_step 1]
  constructor
  · have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
    have hm : ((8912507/10000000 : ℝ))^1 ≤ ((10:ℝ)^(-(1/20 : ℝ)))^1 := pow_le_pow_left₀ h0 hq.1 1
    have hp : (713/800 : ℝ) ≤ ((8912507/10000000 : ℝ))^1 := by norm_num
    linarith only [hm, hp]
  · have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
      have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      linarith only [hq.1, hq0]
    have hm : ((10:ℝ)^(-(1/20 : ℝ)))^1 ≤ ((8912511/10000000 : ℝ))^1 := pow_le_pow_left₀ h0 hq.2 1
    have hp : ((8912511/10000000 : ℝ))^1 ≤ (44563/50000 : ℝ) := by norm_num
    linarith only [hm, hp]

private lemma c_bounds_2 : (9929/12500 : ℝ) ≤ (10:ℝ)^(-((2:ℕ):ℝ)/20) ∧
    (10:ℝ)^(-((2:ℕ):ℝ)/20) ≤ (79433/100000 : ℝ) := by
  have hq := q_bounds_10
  rw [ten_step 2]
  constructor
  · have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
    have hm : ((8912507/10000000 : ℝ))^2 ≤ ((10:ℝ)^(-(1/20 : ℝ)))^2 := pow_le_pow_left₀ h0 hq.1 2
    have hp : (9929/12500 : ℝ) ≤ ((8912507/10000000 : ℝ))^2 := by norm_num
    linarith only [hm, hp]
  · have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
      have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      linarith only [hq.1, hq0]
    have hm : ((10:ℝ)^(-(1/20 : ℝ)))^2 ≤ ((8912511/10000000 : ℝ))^2 := pow_le_pow_left₀ h0 hq.2 2
    have hp : ((8912511/10000000 : ℝ))^2 ≤ (79433/100000 : ℝ) := by norm_num
    linarith only [hm, hp]

private lemma c_bounds_3 : (35397/50000 : ℝ) ≤ (10:ℝ)^(-((3:ℕ):ℝ)/20) ∧
    (10:ℝ)^(-((3:ℕ):ℝ)/20) ≤ (14159/20000 : ℝ) := by
  have hq := q_bounds_10
  rw [ten_step 3]
  constructor
  · have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
    have hm : ((8912507/10000000 : ℝ))^3 ≤ ((10:ℝ)^(-(1/20 : ℝ)))^3 := pow_le_pow_left₀ h0 hq.1 3
    have hp : (35397/50000 : ℝ) ≤ ((8912507/10000000 : ℝ))^3 := by norm_num
    linarith only [hm, hp]
  · have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
      have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      linarith only [hq.1, hq0]
    have hm : ((10:ℝ)^(-(1/20 : ℝ)))^3 ≤ ((8912511/10000000 : ℝ))^3 := pow_le_pow_left₀ h0 hq.2 3
    have hp : ((8912511/10000000 : ℝ))^3 ≤ (14159/20000 : ℝ) := by norm_num
    linarith only [hm, hp]

private lemma c_bounds_4 : (12619/20000 : ℝ) ≤ (10:ℝ)^(-((4:ℕ):ℝ)/20) ∧
    (10:ℝ)^(-((4:ℕ):ℝ)/20) ≤ (7887/12500 : ℝ) := by
  have hq := q_bounds_10
  rw [ten_step 4]
  constructor
  · have h0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
    have hm : ((8912507/10000000 : ℝ))^4 ≤ ((10:ℝ)^(-(1/20 : ℝ)))^4 := pow_le_pow_left₀ h0 hq.1 4
    have hp : (12619/20000 : ℝ) ≤ ((8912507/10000000 : ℝ))^4 := by norm_num
    linarith only [hm, hp]
  · have h0 : (0:ℝ) ≤ (10:ℝ)^(-(1/20 : ℝ)) := by
      have hq0 : (0:ℝ) ≤ (8912507/10000000 : ℝ) := by norm_num
      linarith only [hq.1, hq0]
    have hm : ((10:ℝ)^(-(1/20 : ℝ)))^4 ≤ ((8912511/10000000 : ℝ))^4 := pow_le_pow_left₀ h0 hq.2 4
    have hp : ((8912511/10000000 : ℝ))^4 ≤ (7887/12500 : ℝ) := by norm_num
    linarith only [hm, hp]

/-! ### The grid values -/

private lemma grid_0_pos : (78/100 : ℝ) ≤ ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ (78/100 : ℝ) ≤ ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_0
  have hTre : ((-47633/50000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ≤ (-19013/20000 : ℝ) := by
    have hc := c_bounds_0
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((0:ℕ):ℝ)/20) * Real.cos (-(3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((0:ℕ):ℝ)/20) (-(3/2))
    rw [hrw]
    have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
    rw [harg, Real.cos_neg]
    have hm := mul_bounds_neg ((10:ℝ)^(-((0:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (1 : ℝ) (1 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((3827/12500 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ≤ (30817/100000 : ℝ) := by
    have hc := c_bounds_0
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = -((10:ℝ)^(-((0:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10)) := by
      rw [hsp]
      rw [cpow_im_real 10 (by norm_num) (-((0:ℕ):ℝ)/20) (-(3/2))]
      have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
      rw [harg, Real.sin_neg, mul_neg]
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((0:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (1 : ℝ) (1 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) =
      (((0:ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = ((0:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = ((0:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hPlo, hPhi, hQlo, hQhi, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hPlo, hPhi, hQlo, hQhi, hTim.1, hTim.2]

private lemma grid_0_neg : (78/100 : ℝ) ≤ ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ -(78/100 : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_0
  have hS2re : (3351/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re := by
    rw [sum_neg_re 0]; exact hPlo
  have hS2imlo : (11721/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im := by
    rw [sum_neg_im 0]; linarith only [hQhi]
  have hS2imhi : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im ≤ (11769/10000 : ℝ) := by
    rw [sum_neg_im 0]; linarith only [hQlo]
  have hTre : ((-47633/50000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ≤ (-19013/20000 : ℝ) := by
    have hc := c_bounds_0
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((0:ℕ):ℝ)/20) * Real.cos ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((0:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((0:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (1 : ℝ) (1 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((-30817/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ (-3827/12500 : ℝ) := by
    have hc := c_bounds_0
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = (10:ℝ)^(-((0:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_im_real 10 (by norm_num) (-((0:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((0:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (1 : ℝ) (1 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) =
      (((0:ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = ((0:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = ((0:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((0:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hS2re, hS2imlo, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hS2re, hS2imhi, hTim.1, hTim.2]

private lemma grid_1_pos : (78/100 : ℝ) ≤ ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ (78/100 : ℝ) ≤ ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_1
  have hTre : ((-84907/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ≤ (-84727/100000 : ℝ) := by
    have hc := c_bounds_1
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((1:ℕ):ℝ)/20) * Real.cos (-(3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((1:ℕ):ℝ)/20) (-(3/2))
    rw [hrw]
    have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
    rw [harg, Real.cos_neg]
    have hm := mul_bounds_neg ((10:ℝ)^(-((1:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (713/800 : ℝ) (44563/50000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((13643/50000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ≤ (13733/50000 : ℝ) := by
    have hc := c_bounds_1
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = -((10:ℝ)^(-((1:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10)) := by
      rw [hsp]
      rw [cpow_im_real 10 (by norm_num) (-((1:ℕ):ℝ)/20) (-(3/2))]
      have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
      rw [harg, Real.sin_neg, mul_neg]
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((1:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (713/800 : ℝ) (44563/50000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) =
      (((1:ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = ((1:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = ((1:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hPlo, hPhi, hQlo, hQhi, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hPlo, hPhi, hQlo, hQhi, hTim.1, hTim.2]

private lemma grid_1_neg : (78/100 : ℝ) ≤ ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ -(78/100 : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_1
  have hS2re : (4073/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re := by
    rw [sum_neg_re 1]; exact hPlo
  have hS2imlo : (11107/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im := by
    rw [sum_neg_im 1]; linarith only [hQhi]
  have hS2imhi : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im ≤ (11151/10000 : ℝ) := by
    rw [sum_neg_im 1]; linarith only [hQlo]
  have hTre : ((-84907/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ≤ (-84727/100000 : ℝ) := by
    have hc := c_bounds_1
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((1:ℕ):ℝ)/20) * Real.cos ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((1:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((1:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (713/800 : ℝ) (44563/50000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((-13733/50000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ (-13643/50000 : ℝ) := by
    have hc := c_bounds_1
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = (10:ℝ)^(-((1:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_im_real 10 (by norm_num) (-((1:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((1:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (713/800 : ℝ) (44563/50000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) =
      (((1:ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = ((1:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = ((1:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((1:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hS2re, hS2imlo, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hS2re, hS2imhi, hTim.1, hTim.2]

private lemma grid_2_pos : (78/100 : ℝ) ≤ ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ (78/100 : ℝ) ≤ ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_2
  have hTre : ((-75673/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ≤ (-9439/12500 : ℝ) := by
    have hc := c_bounds_2
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((2:ℕ):ℝ)/20) * Real.cos (-(3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((2:ℕ):ℝ)/20) (-(3/2))
    rw [hrw]
    have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
    rw [harg, Real.cos_neg]
    have hm := mul_bounds_neg ((10:ℝ)^(-((2:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (9929/12500 : ℝ) (79433/100000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((24319/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ≤ (24479/100000 : ℝ) := by
    have hc := c_bounds_2
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = -((10:ℝ)^(-((2:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10)) := by
      rw [hsp]
      rw [cpow_im_real 10 (by norm_num) (-((2:ℕ):ℝ)/20) (-(3/2))]
      have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
      rw [harg, Real.sin_neg, mul_neg]
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((2:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (9929/12500 : ℝ) (79433/100000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) =
      (((2:ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = ((2:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = ((2:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hPlo, hPhi, hQlo, hQhi, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hPlo, hPhi, hQlo, hQhi, hTim.1, hTim.2]

private lemma grid_2_neg : (78/100 : ℝ) ≤ ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ -(78/100 : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_2
  have hS2re : (591/1250 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re := by
    rw [sum_neg_re 2]; exact hPlo
  have hS2imlo : (2631/2500 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im := by
    rw [sum_neg_im 2]; linarith only [hQhi]
  have hS2imhi : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im ≤ (10567/10000 : ℝ) := by
    rw [sum_neg_im 2]; linarith only [hQlo]
  have hTre : ((-75673/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ≤ (-9439/12500 : ℝ) := by
    have hc := c_bounds_2
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((2:ℕ):ℝ)/20) * Real.cos ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((2:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((2:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (9929/12500 : ℝ) (79433/100000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((-24479/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ (-24319/100000 : ℝ) := by
    have hc := c_bounds_2
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = (10:ℝ)^(-((2:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_im_real 10 (by norm_num) (-((2:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((2:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (9929/12500 : ℝ) (79433/100000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) =
      (((2:ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = ((2:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = ((2:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((2:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hS2re, hS2imlo, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hS2re, hS2imhi, hTim.1, hTim.2]

private lemma grid_3_pos : (78/100 : ℝ) ≤ ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ (78/100 : ℝ) ≤ ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_3
  have hTre : ((-16861/25000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ≤ (-673/1000 : ℝ) := by
    have hc := c_bounds_3
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((3:ℕ):ℝ)/20) * Real.cos (-(3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((3:ℕ):ℝ)/20) (-(3/2))
    rw [hrw]
    have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
    rw [harg, Real.cos_neg]
    have hm := mul_bounds_neg ((10:ℝ)^(-((3:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (35397/50000 : ℝ) (14159/20000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((10837/50000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ≤ (21817/100000 : ℝ) := by
    have hc := c_bounds_3
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = -((10:ℝ)^(-((3:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10)) := by
      rw [hsp]
      rw [cpow_im_real 10 (by norm_num) (-((3:ℕ):ℝ)/20) (-(3/2))]
      have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
      rw [harg, Real.sin_neg, mul_neg]
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((3:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (35397/50000 : ℝ) (14159/20000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) =
      (((3:ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = ((3:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = ((3:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hPlo, hPhi, hQlo, hQhi, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hPlo, hPhi, hQlo, hQhi, hTim.1, hTim.2]

private lemma grid_3_neg : (78/100 : ℝ) ≤ ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ -(78/100 : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_3
  have hS2re : (5319/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re := by
    rw [sum_neg_re 3]; exact hPlo
  have hS2imlo : (9977/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im := by
    rw [sum_neg_im 3]; linarith only [hQhi]
  have hS2imhi : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im ≤ (5009/5000 : ℝ) := by
    rw [sum_neg_im 3]; linarith only [hQlo]
  have hTre : ((-16861/25000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ≤ (-673/1000 : ℝ) := by
    have hc := c_bounds_3
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((3:ℕ):ℝ)/20) * Real.cos ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((3:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((3:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (35397/50000 : ℝ) (14159/20000 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((-21817/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ (-10837/50000 : ℝ) := by
    have hc := c_bounds_3
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = (10:ℝ)^(-((3:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_im_real 10 (by norm_num) (-((3:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((3:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (35397/50000 : ℝ) (14159/20000 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) =
      (((3:ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = ((3:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = ((3:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((3:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hS2re, hS2imlo, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hS2re, hS2imhi, hTim.1, hTim.2]

private lemma grid_4_pos : (78/100 : ℝ) ≤ ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ (78/100 : ℝ) ≤ ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_4
  have hTre : ((-60109/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ≤ (-59981/100000 : ℝ) := by
    have hc := c_bounds_4
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((4:ℕ):ℝ)/20) * Real.cos (-(3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((4:ℕ):ℝ)/20) (-(3/2))
    rw [hrw]
    have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
    rw [harg, Real.cos_neg]
    have hm := mul_bounds_neg ((10:ℝ)^(-((4:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (12619/20000 : ℝ) (7887/12500 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((19317/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ≤ (4861/25000 : ℝ) := by
    have hc := c_bounds_4
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) = ((-((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = -((10:ℝ)^(-((4:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10)) := by
      rw [hsp]
      rw [cpow_im_real 10 (by norm_num) (-((4:ℕ):ℝ)/20) (-(3/2))]
      have harg : (-(3/2) * Real.log 10 : ℝ) = -((3/2) * Real.log 10) := by ring
      rw [harg, Real.sin_neg, mul_neg]
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((4:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (12619/20000 : ℝ) (7887/12500 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) =
      (((4:ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re = ((4:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im = ((4:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).im + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hPlo, hPhi, hQlo, hQhi, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hPlo, hPhi, hQlo, hQhi, hTim.1, hTim.2]

private lemma grid_4_neg : (78/100 : ℝ) ≤ ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ -(78/100 : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := are_aim_4
  have hS2re : (117/200 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re := by
    rw [sum_neg_re 4]; exact hPlo
  have hS2imlo : (9459/10000 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im := by
    rw [sum_neg_im 4]; linarith only [hQhi]
  have hS2imhi : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im ≤ (9497/10000 : ℝ) := by
    rw [sum_neg_im 4]; linarith only [hQlo]
  have hTre : ((-60109/100000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re ≤ (-59981/100000 : ℝ) := by
    have hc := c_bounds_4
    have hcs := cos_bounds_10
    have hcs' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
        Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = (10:ℝ)^(-((4:ℕ):ℝ)/20) * Real.cos ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_re_real 10 (by norm_num) (-((4:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((4:ℕ):ℝ)/20)) (Real.cos ((3/2) * Real.log 10))
      (12619/20000 : ℝ) (7887/12500 : ℝ) (-952657/1000000 : ℝ) (-950657/1000000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hTim : ((-4861/25000 : ℝ) : ℝ) ≤ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ∧ ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im ≤ (-19317/100000 : ℝ) := by
    have hc := c_bounds_4
    have hcs := sin_bounds_10
    have hcs' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
        Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
      have h0 := abs_le.mp hcs; constructor <;> linarith only [h0.1, h0.2]
    have hsp : (1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) = ((-((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have hrw : ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = (10:ℝ)^(-((4:ℕ):ℝ)/20) * Real.sin ((3/2) * Real.log 10) := by
      rw [hsp]
      exact cpow_im_real 10 (by norm_num) (-((4:ℕ):ℝ)/20) (3/2)
    rw [hrw]
    have hm := mul_bounds_neg ((10:ℝ)^(-((4:ℕ):ℝ)/20)) (Real.sin ((3/2) * Real.log 10))
      (12619/20000 : ℝ) (7887/12500 : ℝ) (-77041/250000 : ℝ) (-76541/250000 : ℝ)
      hc.1 hc.2 (by norm_num) hcs'.1 hcs'.2 (by norm_num)
    constructor <;> linarith only [hm.1, hm.2]
  have hcoef : (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) =
      (((4:ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  have hEre : ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re = ((4:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im + ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).re := by
    rw [hcoef]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    try ring
  have hEim : ((((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)) + (((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im = ((4:ℝ)/20) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).im - (3/2) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I)).re + ((((10:ℝ):ℂ))^(1 - (((1 + ((4:ℕ):ℝ)/20 : ℝ) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I))).im := by
    rw [hcoef]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    try ring
  constructor
  · rw [hEre]; linarith only [hS2re, hS2imlo, hTre.1, hTre.2]
  · rw [hEim]; linarith only [hS2re, hS2imhi, hTim.1, hTim.2]

/-- Proved here: the main part at the ten grid points `1 + k/20 ± 3i/2`, `k ≤ 4`, of the two
pieces, the finite evaluation step of `norm_main_part_ge`; each value is a sum of ten complex
powers `n^{-u}`, evaluated with explicit `exp`, `cos`, `sin` and `log` bounds.  mpmath gives the
minimum `1.1479`; the bounds proved below give `‖M‖ ≥ 1.1031` at all ten points. -/
theorem norm_main_part_grid_ge (k : ℕ) (hk : k ≤ 4) (y : ℝ) (hy : y = 3 / 2 ∨ y = -(3 / 2)) :
    11 / 10 ≤ ‖((1 + (k : ℝ) / 20 : ℝ) + y * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + y * I)) +
      (10 : ℂ) ^ (1 - (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + y * I))‖ := by
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk5 with rfl | rfl | rfl | rfl | rfl
  · rcases hy with h | h
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im _ grid_0_pos.1 grid_0_pos.2
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im_neg _ grid_0_neg.1 (by linarith only [grid_0_neg.2])
  · rcases hy with h | h
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im _ grid_1_pos.1 grid_1_pos.2
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im_neg _ grid_1_neg.1 (by linarith only [grid_1_neg.2])
  · rcases hy with h | h
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im _ grid_2_pos.1 grid_2_pos.2
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im_neg _ grid_2_neg.1 (by linarith only [grid_2_neg.2])
  · rcases hy with h | h
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im _ grid_3_pos.1 grid_3_pos.2
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im_neg _ grid_3_neg.1 (by linarith only [grid_3_neg.2])
  · rcases hy with h | h
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im _ grid_4_pos.1 grid_4_pos.2
    · subst h
      have hb : ((10:ℂ)) = (((10:ℝ):ℂ)) := by norm_num
      simp only [hb]
      exact norm_ge_of_re_im_neg _ grid_4_neg.1 (by linarith only [grid_4_neg.2])


/-! ## Euler–Maclaurin at `N = 10` and the two leaves -/

private lemma sum_range_eleven (u : ℂ) (hu0 : u ≠ 0) :
    (∑ n ∈ Finset.range (10 + 1), (1:ℂ) / (n : ℂ) ^ u)
      = ∑ n ∈ Finset.Icc (1:ℕ) 10, 1 / (n:ℂ)^u := by
  have h0 : (1:ℂ) / ((0:ℕ) : ℂ) ^ u = 0 := by
    have hz : ((0:ℕ) : ℂ) = 0 := by norm_num
    rw [hz, zero_cpow hu0, div_zero]
  have h1 : (∑ n ∈ Finset.range (10 + 1), (1:ℂ) / (n : ℂ) ^ u)
      = (∑ k ∈ Finset.range 10, (1:ℂ) / ((k+1 : ℕ) : ℂ) ^ u) + (1:ℂ) / ((0:ℕ) : ℂ) ^ u :=
    Finset.sum_range_succ' (fun n => (1:ℂ) / (n : ℂ) ^ u) 10
  rw [h1, h0, add_zero]
  rw [Finset.Icc_eq_Ico, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.add_comm 1 k]

private lemma zeta_em_ten {u : ℂ} (hre : 0 < u.re) (hu1 : u ≠ 1) :
    riemannZeta u = (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/((n:ℂ)^u))
      + (10:ℂ)^(1-u)/(u-1) - (10:ℂ)^(-u)/2
      + u * ∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) / (x:ℂ)^(u+1) := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have h := Zeta0EqZeta (N := 10) (by norm_num) hre hu1
  rw [← h, riemannZeta0]
  simp only [Nat.cast_ofNat]
  have hsum := sum_range_eleven u hu0
  rw [hsum]
  have h1u : (1:ℂ) - u = -(u - 1) := by ring
  rw [h1u, div_neg, neg_div, neg_neg]
  ring


/-- The sawtooth tail of Euler–Maclaurin at `N = 10` is at most `(1/2)·10^{-σ}/σ`, the `1/2`
that `ZetaBnd_aux1b` drops. -/
private lemma tail_integral_le {u : ℂ} (hre : 1 ≤ u.re) :
    ‖∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) / (x:ℂ)^(u+1)‖
      ≤ (1/2) * (10:ℝ)^(-u.re) / u.re := by
  have hu : 0 < u.re := by linarith
  have h10 : (0:ℝ) < 10 := by norm_num
  have ha : -u.re - 1 < -1 := by linarith
  have hg : IntegrableOn (fun x : ℝ => (1/2) * x ^ (-u.re - 1)) (Set.Ioi (10:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha h10).const_mul (1/2)
  have hkey : ∫ x in Set.Ioi (10:ℝ), (1/2) * x ^ (-u.re - 1) = (1/2) * (10:ℝ)^(-u.re) / u.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha h10]
    have e : -u.re - 1 + 1 = -u.re := by ring
    rw [e]
    field_simp
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ x in Set.Ioi (10:ℝ), ‖(⌊x⌋ + 1/2 - x) / (x:ℂ)^(u+1)‖
      ≤ ∫ x in Set.Ioi (10:ℝ), (1/2) * x ^ (-u.re - 1) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) hg ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    simp only
    have hx0 : (0:ℝ) < x := lt_trans h10 hx
    rw [ZetaSum_aux1_4' x hx0 u]
    have hre1 : (u+1).re = u.re + 1 := by simp
    rw [hre1]
    have hsaw : ‖(⌊x⌋ + 1/2 - x : ℝ)‖ ≤ 1/2 := ZetaSum_aux1_3 x
    have hxp : (0:ℝ) < x ^ (u.re + 1) := Real.rpow_pos_of_pos hx0 _
    have hrw : (1/2) * x ^ (-u.re - 1) = (1/2) / x ^ (u.re + 1) := by
      rw [show -u.re - 1 = -(u.re + 1) from by ring, Real.rpow_neg hx0.le]
      ring
    rw [hrw]
    exact div_le_div_of_nonneg_right hsaw hxp.le
  exact hmono.trans (le_of_eq hkey)

/-- `10^{-Re u} ≤ 1/10` for `Re u ≥ 1`. -/
private lemma ten_rpow_le {u : ℂ} (h1 : 1 ≤ u.re) : (10:ℝ)^(-u.re) ≤ 1/10 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
    (show -u.re ≤ -1 by linarith)
  have h10 : (10:ℝ) ^ (-1 : ℝ) = 1/10 := by
    rw [Real.rpow_neg_one]
    norm_num
  rwa [h10] at h

/-- `‖10^{-u}‖ = 10^{-Re u} ≤ 1/10` for `Re u ≥ 1`. -/
private lemma norm_ten_cpow_neg_le {u : ℂ} (h1 : 1 ≤ u.re) : ‖(10:ℂ)^(-u)‖ ≤ 1/10 := by
  have hbase : ((10:ℂ)) = ((10:ℝ) : ℂ) := by norm_num
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 10)]
  simpa using ten_rpow_le h1

/-- `‖u - 1‖ ≤ 1.52` and `‖u‖ ≤ 2` on the two pieces. -/
private lemma norm_sub_one_le {u : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) : ‖u - 1‖ ≤ 1.52 := by
  have hsq : ‖u - 1‖ ^ 2 = (u.re - 1) ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    ring
  have him2 : u.im ^ 2 = 9/4 := by
    rcases him with h | h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg (u - 1), sq_nonneg (u.re - 1)]

private lemma norm_self_le {u : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) : ‖u‖ ≤ 2 := by
  have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him2 : u.im ^ 2 = 9/4 := by
    rcases him with h | h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg u, sq_nonneg u.re, h1]

/-- `g(u) = (u-1)ζ(u)` differs from the ten term main part by at most `1/4`. -/
private lemma g_sub_main_part_le {u : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) :
    ‖(u-1) * riemannZeta u
      - ((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u))‖ ≤ 1/4 := by
  have hu1 : u ≠ 1 := by
    rintro rfl
    rcases him with h | h <;> norm_num at h
  have hre : 0 < u.re := by linarith
  set J : ℂ := ∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) / (x:ℂ)^(u+1) with hJ
  have hkey : (u-1) * riemannZeta u
      = ((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u))
        + (-((u-1) * ((10:ℂ)^(-u)/2)) + (u-1)*u*J) := by
    rw [zeta_em_ten hre hu1, hJ]
    field_simp
    ring
  have hJb : ‖J‖ ≤ 1/20 := by
    rw [hJ]
    refine (tail_integral_le h1).trans ?_
    have h10 := ten_rpow_le h1
    have hu : (0:ℝ) < u.re := by linarith
    have hstep1 : (1/2) * (10:ℝ)^(-u.re) / u.re ≤ (1/2) * (1/10) / u.re :=
      div_le_div_of_nonneg_right (by linarith) hu.le
    have hstep2 : (1/2) * (1/10 : ℝ) / u.re ≤ 1/20 := by
      rw [div_le_iff₀ hu]
      nlinarith
    linarith
  have hA : ‖(u-1) * ((10:ℂ)^(-u)/2)‖ ≤ 19/250 := by
    rw [norm_mul, norm_div]
    have h2' : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2']
    have h10 := norm_ten_cpow_neg_le h1
    have h1' := norm_sub_one_le h1 h2 him
    have hprod : ‖u - 1‖ * ‖(10:ℂ)^(-u)‖ ≤ 1.52 * (1/10) :=
      mul_le_mul h1' h10 (norm_nonneg _) (by norm_num)
    linarith
  have hB : ‖(u-1)*u*J‖ ≤ 19/125 := by
    rw [norm_mul, norm_mul]
    have h1' := norm_sub_one_le h1 h2 him
    have h2' := norm_self_le h1 h2 him
    have hprod : ‖u - 1‖ * ‖u‖ * ‖J‖ ≤ 1.52 * 2 * (1/20) := by
      have h12 : ‖u - 1‖ * ‖u‖ ≤ 1.52 * 2 :=
        mul_le_mul h1' h2' (norm_nonneg _) (by norm_num)
      have h3 : ‖u - 1‖ * ‖u‖ * ‖J‖ ≤ (1.52 * 2) * (1/20) :=
        mul_le_mul h12 hJb (norm_nonneg _) (by norm_num)
      linarith
    linarith
  rw [hkey]
  have hsub : ((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u)
        + (-((u-1) * ((10:ℂ)^(-u)/2)) + (u-1)*u*J))
      - ((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u))
      = (-((u-1) * ((10:ℂ)^(-u)/2)) + (u-1)*u*J) := by ring
  rw [hsub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  linarith

/-! ### The main part `M(u) = (u-1)∑_{n≤10} n^{-u} + 10^{1-u}` is `11`-Lipschitz -/

/-- `‖∑_{n≤10} n^{-u}‖ ≤ 3` on `Re u ≥ 1`. -/
private lemma norm_sum_le_three (x y : ℝ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((x:ℂ) + y*Complex.I)‖ ≤ 3 := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (1:ℕ) 10,
      ‖(1:ℂ)/(n:ℂ)^((x:ℂ) + y*Complex.I)‖ ≤ ((n:ℝ))⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hbase : ((n:ℂ)) = ((n:ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hbase, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (((x:ℂ) + y*Complex.I)).re = x := by simp
    rw [hre]
    have hge : (n:ℝ) ≤ (n:ℝ)^x := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1' (show (1:ℝ) ≤ x by linarith)
      rwa [Real.rpow_one] at h
    simpa [one_div] using one_div_le_one_div_of_le hn0 hge
  refine (Finset.sum_le_sum hterm).trans ?_
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hIcc]
  norm_num [Finset.sum_insert]

/-- `‖∑_{n≤10} log n · n^{-u}‖ ≤ 2.7` on `Re u ≥ 1`. -/
private lemma norm_sum_log_le (x y : ℝ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc (1:ℕ) 10, (Complex.log (n:ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I)))‖ ≤ 2.7 := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (1:ℕ) 10,
      ‖Complex.log (n:ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))‖ ≤ ((n:ℝ))⁻¹ * Real.log n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    rw [norm_mul, norm_complex_log_ofNat, norm_div, norm_one]
    have hbase : ((n:ℂ)) = ((n:ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (((x:ℂ) + y*Complex.I)).re = x := by simp
    rw [hre]
    have hge : (n:ℝ) ≤ (n:ℝ)^x := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1' (show (1:ℝ) ≤ x by linarith)
      rwa [Real.rpow_one] at h
    have hinv : (1:ℝ) / (n:ℝ)^x ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn0 hge
    calc Real.log n * (1 / (n:ℝ) ^ x) ≤ Real.log n * (1/(n:ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (Real.log_nonneg hn1')
      _ = ((n:ℝ))⁻¹ * Real.log n := by rw [one_div]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hIcc]
  have h2 := log_bounds_2.2
  have h3 := log_bounds_3.2
  have h4 := log_bounds_4.2
  have h5 := log_bounds_5.2
  have h6 := log_bounds_6.2
  have h7 := log_bounds_7.2
  have h8 := log_bounds_8.2
  have h9 := log_bounds_9.2
  have h10 := log_bounds_10.2
  norm_num [Finset.sum_insert]
  linarith

/-! ### Derivatives of the main part along a horizontal line -/

/-- Derivative of `t ↦ (n : ℂ) ^ (-(t + iy))`. -/
private lemma hasDerivAt_cpow_line (n : ℕ) (hn : 1 ≤ n) (y x : ℝ) :
    HasDerivAt (fun t : ℝ => (n:ℂ) ^ (-((t:ℂ) + y*Complex.I)))
      (-(Complex.log (n:ℂ)) * ((n:ℂ) ^ (-((x:ℂ) + y*Complex.I)))) x := by
  have hn0 : (n:ℂ) ≠ 0 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    exact_mod_cast h.ne'
  have h0 : HasDerivAt (fun t : ℝ => ((t:ℂ))) (1:ℂ) x := by
    convert Complex.ofRealCLM.hasDerivAt using 1
    · ext t; rfl
    · simp
  have hinner : HasDerivAt (fun t : ℝ => -((t:ℂ) + y*Complex.I)) (-1) x :=
    (h0.add_const (y*Complex.I)).neg
  have houter : HasDerivAt (fun s : ℂ => (n:ℂ)^s)
      ((n:ℂ)^(-((x:ℂ) + y*Complex.I)) * Complex.log (n:ℂ)) (-((x:ℂ) + y*Complex.I)) :=
    (hasStrictDerivAt_const_cpow (x := (n:ℂ)) (Or.inl hn0)).hasDerivAt
  have hcomp := houter.comp x hinner
  have h2 : HasDerivAt ((fun s : ℂ => (n:ℂ)^s) ∘ (fun t : ℝ => -((t:ℂ) + y*Complex.I)))
      (-(Complex.log (n:ℂ)) * ((n:ℂ) ^ (-((x:ℂ) + y*Complex.I)))) x := by
    refine hcomp.congr_deriv ?_
    ring
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
  simp only [Function.comp_apply]

/-- Derivative of `t ↦ 1/(n ^{t + iy})`. -/
private lemma hasDerivAt_term (n : ℕ) (hn : 1 ≤ n) (y x : ℝ) :
    HasDerivAt (fun t : ℝ => (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
      (-(Complex.log (n:ℂ)) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) x := by
  have heq : ∀ t : ℝ, (n:ℂ)^(-((t:ℂ) + y*Complex.I)) = 1/(n:ℂ)^((t:ℂ) + y*Complex.I) := by
    intro t
    rw [Complex.cpow_neg (n:ℂ) ((t:ℂ) + y*Complex.I), one_div]
  have h2 : HasDerivAt (fun t : ℝ => (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
      (-(Complex.log (n:ℂ)) * ((n:ℂ) ^ (-((x:ℂ) + y*Complex.I)))) x :=
    (hasDerivAt_cpow_line n hn y x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (heq t).symm)
  rw [heq x] at h2
  exact h2

/-- Derivative of the ten term sum along the line. -/
private lemma hasDerivAt_S (y x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
      (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (-(Complex.log (n:ℂ)) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I)))) x := by
  exact HasDerivAt.fun_sum (fun n hn => hasDerivAt_term n (Finset.mem_Icc.mp hn).1 y x)

/-- Derivative of `t ↦ (10 : ℂ) ^ (1 - (t + iy))`. -/
private lemma hasDerivAt_ten (y x : ℝ) :
    HasDerivAt (fun t : ℝ => (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I)))
      (-(Complex.log (10:ℂ)) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))) x := by
  have h0 : HasDerivAt (fun t : ℝ => ((t:ℂ))) (1:ℂ) x := by
    convert Complex.ofRealCLM.hasDerivAt using 1
    · ext t; rfl
    · simp
  have hinner : HasDerivAt (fun t : ℝ => 1 - ((t:ℂ) + y*Complex.I)) (-1) x :=
    (h0.add_const (y*Complex.I)).const_sub 1
  have hbase0 : (10:ℂ) ≠ 0 := by norm_num
  have houter : HasDerivAt (fun s : ℂ => (10:ℂ)^s)
      ((10:ℂ)^(1 - ((x:ℂ) + y*Complex.I)) * Complex.log (10:ℂ)) (1 - ((x:ℂ) + y*Complex.I)) :=
    (hasStrictDerivAt_const_cpow (x := (10:ℂ)) (Or.inl hbase0)).hasDerivAt
  have hcomp := houter.comp x hinner
  have h2 : HasDerivAt ((fun s : ℂ => (10:ℂ)^s) ∘ (fun t : ℝ => 1 - ((t:ℂ) + y*Complex.I)))
      (-(Complex.log (10:ℂ)) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))) x := by
    refine hcomp.congr_deriv ?_
    ring
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
  simp only [Function.comp_apply]

/-- Derivative of the whole main part `M` along the line `t ↦ t + iy`. -/
private lemma hasDerivAt_M (y x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t:ℂ) + y*Complex.I - 1) *
        (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
        + (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I)))
      ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((x:ℂ) + y*Complex.I))
        - ((x:ℂ) + y*Complex.I - 1) *
          (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (Complex.log (n:ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))))
        - Complex.log (10:ℂ) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))) x := by
  have h0 : HasDerivAt (fun t : ℝ => ((t:ℂ))) (1:ℂ) x := by
    convert Complex.ofRealCLM.hasDerivAt using 1
    · ext t; rfl
    · simp
  have hw : HasDerivAt (fun t : ℝ => ((t:ℂ) + y*Complex.I - 1)) 1 x :=
    ((h0.add_const (y*Complex.I)).sub_const 1)
  have hS := hasDerivAt_S y x
  have hprod := hw.mul hS
  have hten := hasDerivAt_ten y x
  have hM := hprod.add hten
  have hfin : ((fun t : ℝ => ((t:ℂ) + y*Complex.I - 1) *
        (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I)))
      + (fun t : ℝ => (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I))))
      =ᶠ[nhds x] (fun t : ℝ => ((t:ℂ) + y*Complex.I - 1) *
        (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
        + (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I))) :=
    Filter.Eventually.of_forall (fun t => rfl)
  refine (hM.congr_of_eventuallyEq hfin).congr_deriv ?_
  have hsum : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        -Complex.log (n:ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I)))
      = -(∑ n ∈ Finset.Icc (1:ℕ) 10,
        Complex.log (n:ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    ring
  rw [hsum]
  ring

/-- `‖M'(x + iy)‖ ≤ 11` on the two pieces. -/
private lemma norm_deriv_M_le (x y : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 6/5)
    (hy : y = 3/2 ∨ y = -(3/2)) :
    ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((x:ℂ) + y*Complex.I))
        - ((x:ℂ) + y*Complex.I - 1) *
          (∑ n ∈ Finset.Icc (1:ℕ) 10, (Complex.log (n:ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))))
        - Complex.log (10:ℂ) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))‖ ≤ 11 := by
  have hS := norm_sum_le_three x y hx1
  have hL := norm_sum_log_le x y hx1
  set u : ℂ := (x:ℂ) + y*Complex.I with hu
  have hure : u.re = x := by simp [hu]
  have huim : u.im = y := by simp [hu]
  have h1' : ‖u - 1‖ ≤ 1.52 :=
    norm_sub_one_le (u := u) (by rw [hure]; linarith) (by rw [hure]; linarith)
      (by rw [huim]; exact hy)
  have hlog : ‖Complex.log (10:ℂ)‖ ≤ 2.31 := by
    have hb : Complex.log ((10:ℝ) : ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_log (le_of_lt (by norm_num : (0:ℝ) < 10)))
    have hbase : ((10:ℂ)) = ((10:ℝ) : ℂ) := by norm_num
    rw [hbase, hb, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have h := log_bounds_10.2
    linarith
  have hten : ‖(10:ℂ)^(1 - u)‖ ≤ 1 := by
    have hbase : ((10:ℂ)) = ((10:ℝ) : ℂ) := by norm_num
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 10)]
    have hre : (1 - u).re = 1 - x := by simp [hure]
    rw [hre]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
      (show 1 - x ≤ 0 by linarith)
    rwa [Real.rpow_zero] at h
  have e1 : ‖(u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
      (Complex.log (n:ℂ) * (1/(n:ℂ)^u)))‖ ≤ 1.52 * 2.7 := by
    rw [norm_mul]
    exact mul_le_mul h1' hL (norm_nonneg _) (by norm_num)
  have e2 : ‖Complex.log (10:ℂ) * (10:ℂ)^(1 - u)‖ ≤ 2.31 * 1 := by
    rw [norm_mul]
    exact mul_le_mul hlog hten (norm_nonneg _) (by norm_num)
  have h2 := norm_sub_le ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u)
      - (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
          (Complex.log (n:ℂ) * (1/(n:ℂ)^u))))
    (Complex.log (10:ℂ) * (10:ℂ)^(1 - u))
  have h3 := norm_sub_le (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u)
    ((u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
          (Complex.log (n:ℂ) * (1/(n:ℂ)^u))))
  linarith

/-- `M` is `11`-Lipschitz along each of the two pieces, ordered version. -/
private lemma main_part_lip_ordered (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6/5) (hb1 : 1 ≤ b.re)
    (hb2 : b.re ≤ 6/5) (him : a.im = b.im) (hy : a.im = 3/2 ∨ a.im = -(3/2))
    (hle : a.re ≤ b.re) :
    ‖((a-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^a) + (10:ℂ)^(1-a)) -
     ((b-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^b) + (10:ℂ)^(1-b))‖ ≤ 11 * ‖a - b‖ := by
  rw [him] at hy
  set F : ℝ → ℂ := fun t : ℝ => ((t:ℂ) + b.im*Complex.I - 1) *
      (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + b.im*Complex.I))
      + (10:ℂ)^(1 - ((t:ℂ) + b.im*Complex.I)) with hF
  set G : ℝ → ℂ := fun t : ℝ =>
      (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + b.im*Complex.I))
      - ((t:ℂ) + b.im*Complex.I - 1) *
        (∑ n ∈ Finset.Icc (1:ℕ) 10, (Complex.log (n:ℂ) * (1/(n:ℂ)^((t:ℂ) + b.im*Complex.I))))
      - Complex.log (10:ℂ) * (10:ℂ)^(1 - ((t:ℂ) + b.im*Complex.I)) with hG
  have hseg : ∀ t ∈ Set.Icc a.re b.re, HasDerivWithinAt F (G t) (Set.Icc a.re b.re) t := by
    intro t ht
    exact (hasDerivAt_M b.im t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a.re b.re, ‖G t‖ ≤ 11 := by
    intro t ht
    refine norm_deriv_M_le t b.im ?_ ?_ hy
    · exact le_trans ha1 ht.1
    · exact le_trans (le_of_lt ht.2) hb2
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := G) (C := 11)
    hseg hbound b.re ⟨hle, le_refl _⟩
  have hb' : b = ((b.re:ℂ) + b.im*Complex.I) := by
    apply Complex.ext <;> simp
  have ha' : a = ((a.re:ℂ) + b.im*Complex.I) := by
    apply Complex.ext <;> simp [him]
  have hFa : F a.re = ((a-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^a) + (10:ℂ)^(1-a)) := by
    simp only [hF]
    conv_rhs => rw [ha']
  have hFb : F b.re = ((b-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^b) + (10:ℂ)^(1-b)) := by
    simp only [hF]
    conv_rhs => rw [hb']
  have hdist : ‖a - b‖ = b.re - a.re := by
    have hd : a - b = ((a.re - b.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [← hFa, ← hFb, norm_sub_rev, hdist]
  exact hmain

/-- `M` is `11`-Lipschitz along each of the two pieces. -/
private lemma main_part_lip (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6/5) (hb1 : 1 ≤ b.re)
    (hb2 : b.re ≤ 6/5) (him : a.im = b.im) (hy : a.im = 3/2 ∨ a.im = -(3/2)) :
    ‖((a-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^a) + (10:ℂ)^(1-a)) -
     ((b-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^b) + (10:ℂ)^(1-b))‖ ≤ 11 * ‖a - b‖ := by
  rcases le_total a.re b.re with hle | hle
  · exact main_part_lip_ordered a b ha1 ha2 hb1 hb2 him hy hle
  · have h := main_part_lip_ordered b a hb1 hb2 ha1 ha2 him.symm (by rw [← him]; exact hy) hle
    rw [norm_sub_rev a b]
    rw [norm_sub_rev]
    exact h

/-- Every `x ∈ [1, 6/5]` is within `1/40` of a grid point `1 + k/20`, `k ≤ 4`.  Proved. -/
private lemma exists_grid_near {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 6 / 5) :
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

/-- The grid values `‖M(1 + k/20 + 3i/2)‖ ≥ 11/10` and their mirror images, from
`norm_main_part_grid_ge`. -/
private lemma grid_norm_ge (k : ℕ) (hk : k ≤ 4) (y : ℝ) (hy : y = 3/2 ∨ y = -(3/2)) :
    11 / 10 ≤ ‖((1 + (k : ℝ) / 20 : ℝ) + y * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + y * I)) +
      (10 : ℂ) ^ (1 - (((1 + (k : ℝ) / 20 : ℝ) : ℂ) + y * I))‖ :=
  norm_main_part_grid_ge k hk y hy

/-- The main part has norm at least `33/40` on the two pieces, from the grid values and the
`11`-Lipschitz bound. -/
private lemma main_part_ge (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) :
    (33/40 : ℝ) ≤ ‖(u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u)‖ := by
  obtain ⟨k, hk, hd⟩ := exists_grid_near h1 h2
  set v : ℂ := ((1 + (k:ℝ)/20 : ℝ) : ℂ) + u.im*Complex.I with hv
  have hvre : v.re = 1 + (k:ℝ)/20 := by simp [hv]
  have hvim : v.im = u.im := by simp [hv]
  have hG : (11/10 : ℝ) ≤ ‖(v-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^v) + (10:ℂ)^(1-v)‖ := by
    rw [hv]
    exact grid_norm_ge k hk u.im him
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hk4 : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  have hL := main_part_lip u v h1 h2
    (by rw [hvre]; linarith) (by rw [hvre]; linarith) hvim.symm him
  have hdist : ‖u - v‖ ≤ 1/40 := by
    have hd' : u - v = ((u.re - (1 + (k:ℝ)/20) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hv]
    rw [hd', Complex.norm_real, Real.norm_eq_abs]
    exact hd
  have hL' : ‖((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u)) -
      ((v-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^v) + (10:ℂ)^(1-v))‖ ≤ 11/40 := by
    refine hL.trans ?_
    linarith
  have htri := norm_sub_norm_le ((v-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^v) + (10:ℂ)^(1-v))
    ((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u))
  rw [norm_sub_rev] at htri
  linarith

/-- LEAF: the lower bound `‖(u - 1) ζ(u)‖ ≥ 1/2` on the two short pieces `1 ≤ Re u ≤ 6/5`,
`Im u = ± 3/2`, the denominator step of the target `border_principal_logDeriv_le_near_one`;
PROVED here from the first order Euler–Maclaurin formula at `N = 10`
(`Zeta0EqZeta`, `riemannZeta0`), the sawtooth bound `‖∫_{10}^∞ (⌊x⌋ + 1/2 - x) x^{-s-1}‖ ≤
(1/2) 10^{-σ}/σ`, the ten term main part grid of `SPLIT_norm_main_part_ge` and its `11`-Lipschitz
bound.  mpmath gives the minimum `1.2149`; here `11/10 - 11/40 - 1/4 = 23/40 ≥ 1/2`. -/
theorem norm_LFunctionTrivChar₁_one_ge_near_one (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5)
    (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 u‖ := by
  have hu1 : u ≠ 1 := by
    rintro rfl
    rcases him with h | h <;> norm_num at h
  have hv : DirichletCharacter.LFunctionTrivChar₁ 1 u = (u-1) * riemannZeta u := by
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hu1]
    simp
  rw [hv]
  have hge := main_part_ge u h1 h2 him
  have hle := g_sub_main_part_le h1 h2 him
  have htri := norm_sub_norm_le ((u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u) + (10:ℂ)^(1-u))
    ((u-1) * riemannZeta u)
  rw [norm_sub_rev] at htri
  linarith


/-! ## Leaf two: `‖g'‖ ≤ 5`

`g'(u) = ζ(u) + (u - 1) ζ'(u)` (Mathlib's `deriv_LFunctionTrivChar₁_apply_of_ne_one`), and `ζ`,
`ζ'` are `ζ₀ 10`, `ζ₀' 10`.  Subtracting the derivative
`Mp(u) = ∑_{n≤10} n^{-u} - (u-1)∑_{n≤10} n^{-u} log n - log 10 · 10^{1-u}` of the main part, the
two finite sums and the pole terms cancel (`deriv_g_sub_main_prime_eq`), leaving
`-10^{-u}/2 + (u-1) log 10 · 10^{-u}/2 + (2u-1) J(u) + (u-1)u J'(u)`, of norm at most `9/10`.
`Mp` is `18`-Lipschitz in `σ` (`main_prime_lip`) and `‖Mp(11/10 ± 3i/2)‖ ≤ 2` (two finite
computations), so `‖Mp‖ ≤ 7/2` on the pieces and `‖g'‖ ≤ 7/2 + 9/10 ≤ 5`. -/

/-- `∑_{n≤10} (log n)^2 / n ≤ 4.4`. -/
private lemma sum_log_sq_le : (∑ n ∈ Finset.Icc (1:ℕ) 10, (Real.log n)^2 / (n:ℝ)) ≤ 4.4 := by
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have h2 := log_bounds_2.2
  have h3 := log_bounds_3.2
  have h4 := log_bounds_4.2
  have h5 := log_bounds_5.2
  have h6 := log_bounds_6.2
  have h7 := log_bounds_7.2
  have h8 := log_bounds_8.2
  have h9 := log_bounds_9.2
  have h10 := log_bounds_10.2
  have g2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have g3 : (0:ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have g4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have g5 : (0:ℝ) ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have g6 : (0:ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have g7 : (0:ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have g8 : (0:ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have g9 : (0:ℝ) ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have g10 : (0:ℝ) ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have e2 : (Real.log 2)^2 ≤ (173287/250000 : ℝ)^2 := by nlinarith
  have e3 : (Real.log 3)^2 ≤ (1098613/1000000 : ℝ)^2 := by nlinarith
  have e4 : (Real.log 4)^2 ≤ (277259/200000 : ℝ)^2 := by nlinarith
  have e5 : (Real.log 5)^2 ≤ (804719/500000 : ℝ)^2 := by nlinarith
  have e6 : (Real.log 6)^2 ≤ (22397/12500 : ℝ)^2 := by nlinarith
  have e7 : (Real.log 7)^2 ≤ (1945911/1000000 : ℝ)^2 := by nlinarith
  have e8 : (Real.log 8)^2 ≤ (1039721/500000 : ℝ)^2 := by nlinarith
  have e9 : (Real.log 9)^2 ≤ (87889/40000 : ℝ)^2 := by nlinarith
  have e10 : (Real.log 10)^2 ≤ (1151293/500000 : ℝ)^2 := by nlinarith
  rw [hIcc]
  norm_num [Finset.sum_insert]
  linarith

/-- The `range 11` form of the log-weighted sum. -/
private lemma sum_range_eleven_log (u : ℂ) :
    (∑ n ∈ Finset.range (10 + 1), -1/(n:ℂ)^u * (Real.log n : ℂ))
      = ∑ n ∈ Finset.Icc (1:ℕ) 10, -1/(n:ℂ)^u * (Real.log n : ℂ) := by
  have hIcc : (Finset.Icc (1:ℕ) 10) = Finset.Ico (1:ℕ) 11 := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, show (11:ℕ) - 1 = 10 from rfl,
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, Real.log_zero, Complex.ofReal_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.add_comm k 1]

/-- The log-weighted sawtooth tail is at most `(1/2)(1/σ² + log 10/σ) 10^{-σ}`. -/
private lemma tail_log_integral_le {u : ℂ} (hre : 1 ≤ u.re) :
    ‖∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x)‖
      ≤ (1/2) * (1/u.re^2 + Real.log 10 / u.re) * (10:ℝ)^(-u.re) := by
  have hu : 0 < u.re := by linarith
  have h10 : (0:ℝ) < 10 := by norm_num
  have ha : -u.re - 1 < -1 := by linarith
  have hg : IntegrableOn (fun x : ℝ => (1/2) * (x ^ (-u.re - 1) * Real.log x))
      (Set.Ioi (10:ℝ)) :=
    (DerivUpperBnd_aux7_4 hu (by norm_num : (1:ℝ) ≤ 10)).const_mul (1/2)
  have hkey : ∫ x in Set.Ioi (10:ℝ), (1/2) * (x ^ (-u.re - 1) * Real.log x)
      = (1/2) * (1/u.re^2 + Real.log 10 / u.re) * (10:ℝ)^(-u.re) := by
    rw [integral_const_mul, DerivUpperBnd_aux7_integral_eq (by norm_num : (1:ℝ) ≤ 10) hu]
    ring
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ x in Set.Ioi (10:ℝ),
      ‖(⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x)‖
      ≤ ∫ x in Set.Ioi (10:ℝ), (1/2) * (x ^ (-u.re - 1) * Real.log x) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0:ℝ) < x := lt_trans h10 hx
    have hx10 : (1:ℝ) ≤ x := by
      have h : (10:ℝ) < x := hx
      linarith
    have hshape : ((⌊x⌋ : ℂ) + 1/2 - (x : ℂ)) = ((((⌊x⌋ : ℤ) : ℝ) + 1/2 - x : ℝ) : ℂ) := by
      push_cast; ring
    have hsaw : ‖((⌊x⌋ : ℂ) + 1/2 - (x : ℂ))‖ ≤ 1/2 := by
      rw [hshape, Complex.norm_real]
      simpa using ZetaSum_aux1_3 x
    have hpow : ‖(x:ℂ)^(-u-1)‖ = x ^ (-u.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    have hp : (0:ℝ) ≤ x ^ (-u.re - 1) := (Real.rpow_pos_of_pos hx0 _).le
    have hl : (0:ℝ) ≤ Real.log x := Real.log_nonneg hx10
    have step1 : ‖((⌊x⌋ : ℂ) + 1/2 - (x : ℂ)) * (x:ℂ)^(-u-1) * (- ((Real.log x : ℝ) : ℂ))‖
        = ‖((⌊x⌋ : ℂ) + 1/2 - (x : ℂ))‖ * (x ^ (-u.re - 1) * Real.log x) := by
      rw [norm_mul, norm_mul, norm_neg, hpow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx10), mul_assoc]
    rw [step1]
    exact mul_le_mul_of_nonneg_right hsaw (mul_nonneg hp hl)
  exact hmono.trans (le_of_eq hkey)

/-- `ζ' = ζ₀'` at `N = 10` on `Re u ≥ 1`. -/
private lemma deriv_zeta_eq {u : ℂ} (h1 : 1 ≤ u.re) (hu1 : u ≠ 1) :
    deriv riemannZeta u = ζ₀' 10 u := by
  have hre : 0 < u.re := by linarith
  have hd : HasDerivAt (riemannZeta0 10) (ζ₀' 10 u) u := HasDerivAtZeta0 (by norm_num) hre hu1
  rw [← hd.deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre,
    isOpen_ne.mem_nhds hu1] with w hw1 hw2
  exact (Zeta0EqZeta (N := 10) (by norm_num) hw1 hw2).symm

/-- `deriv (LFunctionTrivChar₁ 1) u = ζ(u) + (u-1) ζ'(u)`. -/
private lemma deriv_triv_eq {u : ℂ} (hu1 : u ≠ 1) :
    deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u
      = riemannZeta u + (u-1) * deriv riemannZeta u := by
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hu1]
  simp
  ring

/-- The main part `Mp` and `g'` differ by the explicit tail expression. -/
private lemma deriv_g_sub_main_prime_eq {u : ℂ} (h1 : 1 ≤ u.re) (hu1 : u ≠ 1) :
    deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u
      - ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u)
          - (u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * (Real.log n : ℂ))
          - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-u))
      = -((10:ℂ)^(-u)/2) + (u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2)
        + (2*u-1) * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1))
        + (u-1)*u * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x)) := by
  have hre : 0 < u.re := by linarith
  have hu0 : u ≠ 0 := by intro h; rw [h] at hre; simp at hre
  rw [deriv_triv_eq hu1, deriv_zeta_eq h1 hu1,
    ← Zeta0EqZeta (N := 10) (by norm_num) hre hu1]
  simp only [riemannZeta0, ζ₀', Nat.cast_ofNat, one_mul]
  rw [sum_range_eleven u hu0, sum_range_eleven_log u]
  have hS1 : (∑ n ∈ Finset.Icc (1:ℕ) 10, -1/(n:ℂ)^u * (Real.log n : ℂ))
      = -(∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * (Real.log n : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    ring
  rw [hS1]
  have hJ1 : (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) / (x:ℂ)^(u+1))
      = ∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hc : (-u - 1 : ℂ) = -(u+1) := by ring
    rw [hc, Complex.cpow_neg, div_eq_mul_inv]
  rw [hJ1]
  set J1 : ℂ := ∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) with hJ1def
  set J2 : ℂ := ∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x) with hJ2def
  field_simp
  ring

/-- `‖J‖ ≤ 1/20` in the product form used by `ζ₀'`. -/
private lemma norm_J_le {u : ℂ} (h1 : 1 ≤ u.re) :
    ‖∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1)‖ ≤ 1/20 := by
  have heq : (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1))
      = ∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) / (x:ℂ)^(u+1) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hc : (-u - 1 : ℂ) = -(u+1) := by ring
    rw [hc, Complex.cpow_neg, div_eq_mul_inv]
    ring
  rw [heq]
  refine (tail_integral_le h1).trans ?_
  have h10 := ten_rpow_le h1
  have hu : (0:ℝ) < u.re := by linarith
  have hstep1 : (1/2) * (10:ℝ)^(-u.re) / u.re ≤ (1/2) * (1/10) / u.re :=
    div_le_div_of_nonneg_right (by linarith) hu.le
  have hstep2 : (1/2) * (1/10 : ℝ) / u.re ≤ 1/20 := by
    rw [div_le_iff₀ hu]
    nlinarith
  linarith

/-- `‖u‖ ≤ 1.921` on the pieces. -/
private lemma norm_self_le' {u : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) : ‖u‖ ≤ 1.921 := by
  have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him2 : u.im ^ 2 = 9/4 := by
    rcases him with h | h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg u, sq_nonneg u.re, h1]

/-- `‖J'‖ ≤ 1/6`. -/
private lemma norm_J'_le {u : ℂ} (h1 : 1 ≤ u.re) :
    ‖∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x)‖ ≤ 1/6 := by
  refine (tail_log_integral_le h1).trans ?_
  have h10 := ten_rpow_le h1
  have hu : (0:ℝ) < u.re := by linarith
  have hlog10 : Real.log 10 ≤ 2.31 := by
    have h := log_bounds_10.2
    linarith
  have hlog0 : (0:ℝ) ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hfac : (1/u.re^2 + Real.log 10 / u.re) ≤ 3.31 := by
    have h1' : (1:ℝ)/u.re^2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h2' : Real.log 10 / u.re ≤ 2.31 := by
      rw [div_le_iff₀ hu]
      nlinarith
    linarith
  have hfac0 : (0:ℝ) ≤ 1/u.re^2 + Real.log 10 / u.re := by positivity
  have hstep : (1/2) * (1/u.re^2 + Real.log 10 / u.re) * (10:ℝ)^(-u.re) ≤ (1/2) * 3.31 * (1/10) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num : (0:ℝ) ≤ 1/2)) h10
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 10) _) (by nlinarith)
    linarith
  linarith

/-- `‖2u - 1‖ ≤ 3.3` on the pieces. -/
private lemma norm_two_mul_sub_one_le {u : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) : ‖2*u - 1‖ ≤ 10/3 := by
  have hsq : ‖2*u - 1‖^2 = (2*u.re - 1)^2 + (2*u.im)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have him2 : u.im^2 = 9/4 := by
    rcases him with h | h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg (2*u - 1), sq_nonneg (2*u.re - 1)]

/-- The tail of `g' - Mp` is at most `1` on the pieces. -/
private lemma deriv_g_sub_main_prime_le {u : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u
      - ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u)
          - (u-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * (Real.log n : ℂ))
          - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-u))‖ ≤ 1 := by
  have hu1 : u ≠ 1 := by
    rintro rfl
    rcases him with h | h <;> norm_num at h
  have hnorm1 := norm_sub_one_le h1 h2 him
  have hnorm2 := norm_self_le h1 h2 him
  have hnorm3 := norm_two_mul_sub_one_le h1 h2 him
  have hJ := norm_J_le (u := u) h1
  have hJ' := norm_J'_le (u := u) h1
  have h10 := norm_ten_cpow_neg_le h1
  have hlog10 : ‖((Real.log 10 : ℝ) : ℂ)‖ ≤ 2.31 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have h := log_bounds_10.2
    linarith
  rw [deriv_g_sub_main_prime_eq h1 hu1]
  have hA : ‖-((10:ℂ)^(-u)/2)‖ ≤ 1/20 := by
    rw [norm_neg, norm_div]
    have h2' : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2']
    linarith
  have hB : ‖(u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2)‖ ≤ 1/5 := by
    rw [norm_mul, norm_mul, norm_div]
    have h2' : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2']
    have hp : ‖u - 1‖ * ‖((Real.log 10 : ℝ) : ℂ)‖ * ‖(10:ℂ)^(-u)‖ ≤ 1.52 * 2.31 * (1/10) := by
      have h12 : ‖u - 1‖ * ‖((Real.log 10 : ℝ) : ℂ)‖ ≤ 1.52 * 2.31 :=
        mul_le_mul hnorm1 hlog10 (norm_nonneg _) (by norm_num)
      exact mul_le_mul h12 h10 (norm_nonneg _) (by norm_num)
    linarith
  have hC : ‖(2*u-1) * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1))‖ ≤ 1/5 := by
    rw [norm_mul]
    have hp : ‖2*u-1‖ * ‖∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1)‖ ≤ (10/3) * (1/20) :=
      mul_le_mul hnorm3 hJ (norm_nonneg _) (by norm_num)
    linarith
  have hD : ‖(u-1)*u * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x))‖ ≤ 1/2 := by
    rw [norm_mul, norm_mul]
    have hp2 : ‖u-1‖ * ‖u‖ ≤ 1.52 * 1.921 :=
      mul_le_mul hnorm1 (norm_self_le' h1 h2 him) (norm_nonneg _) (by norm_num)
    have hp : ‖u-1‖ * ‖u‖ * ‖∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x)‖
        ≤ (1.52 * 1.921) * (1/6) :=
      mul_le_mul hp2 hJ' (norm_nonneg _) (by norm_num)
    linarith
  have hstep : ‖-((10:ℂ)^(-u)/2) + (u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2)
      + (2*u-1) * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1))
      + (u-1)*u * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x))‖
      ≤ ‖-((10:ℂ)^(-u)/2)‖ + ‖(u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2)‖
        + ‖(2*u-1) * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1))‖
        + ‖(u-1)*u * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x))‖ := by
    have a1 := norm_add_le (-((10:ℂ)^(-u)/2) + (u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2)
      + (2*u-1) * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1)))
      ((u-1)*u * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1) * (- Real.log x)))
    have a2 := norm_add_le (-((10:ℂ)^(-u)/2) + (u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2))
      ((2*u-1) * (∫ x in Set.Ioi (10:ℝ), (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-u-1)))
    have a3 := norm_add_le (-((10:ℂ)^(-u)/2)) ((u-1) * ((Real.log 10 : ℝ) : ℂ) * ((10:ℂ)^(-u)/2))
    linarith
  linarith



/-- `‖∑_{n≤10} (log n)^2 n^{-u}‖ ≤ 4.4` on `Re u ≥ 1`. -/
private lemma norm_sum_log_sq_le (x y : ℝ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc (1:ℕ) 10, ((Real.log n : ℝ) : ℂ)^2 * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))‖
      ≤ 4.4 := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (1:ℕ) 10,
      ‖((Real.log n : ℝ) : ℂ)^2 * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))‖ ≤ (Real.log n)^2 / (n:ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hbase : ((n:ℂ)) = ((n:ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_div, norm_one,
      hbase, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (((x:ℂ) + y*Complex.I)).re = x := by simp
    rw [hre]
    have hge : (n:ℝ) ≤ (n:ℝ)^x := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1' (show (1:ℝ) ≤ x by linarith)
      rwa [Real.rpow_one] at h
    have hinv : (1:ℝ) / (n:ℝ)^x ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn0 hge
    calc (Real.log n)^2 * (1 / (n:ℝ) ^ x) ≤ (Real.log n)^2 * (1/(n:ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ = (Real.log n)^2 / (n:ℝ) := by rw [one_div]; ring
  exact (Finset.sum_le_sum hterm).trans sum_log_sq_le

/-- `‖∑_{n≤10} (log n) n^{-u}‖ ≤ 2.7` in the `↑(Real.log n)` form. -/
private lemma norm_sum_log_le_re (x y : ℝ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc (1:ℕ) 10, ((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))‖ ≤ 2.7 := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (1:ℕ) 10,
      ‖((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))‖ ≤ (Real.log n) / (n:ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hbase : ((n:ℂ)) = ((n:ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1'),
      norm_div, norm_one, hbase, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (((x:ℂ) + y*Complex.I)).re = x := by simp
    rw [hre]
    have hge : (n:ℝ) ≤ (n:ℝ)^x := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1' (show (1:ℝ) ≤ x by linarith)
      rwa [Real.rpow_one] at h
    have hinv : (1:ℝ) / (n:ℝ)^x ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn0 hge
    calc Real.log n * (1 / (n:ℝ) ^ x) ≤ Real.log n * (1/(n:ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (Real.log_nonneg hn1')
      _ = Real.log n / (n:ℝ) := by rw [one_div]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
    ext x; simp [Finset.mem_Icc]; omega
  have h2 := log_bounds_2.2
  have h3 := log_bounds_3.2
  have h4 := log_bounds_4.2
  have h5 := log_bounds_5.2
  have h6 := log_bounds_6.2
  have h7 := log_bounds_7.2
  have h8 := log_bounds_8.2
  have h9 := log_bounds_9.2
  have h10 := log_bounds_10.2
  rw [hIcc]
  norm_num [Finset.sum_insert]
  linarith

/-- Derivative of `t ↦ 1/(n ^{t + iy})`, in the `↑(Real.log n)` form. -/
private lemma hasDerivAt_term_re (n : ℕ) (hn : 1 ≤ n) (y x : ℝ) :
    HasDerivAt (fun t : ℝ => (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
      (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hlogeq : Complex.log ((n:ℕ) : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hn0))
  have h := hasDerivAt_term n hn y x
  rw [hlogeq] at h
  exact h

/-- Derivative of the log-weighted sum. -/
private lemma hasDerivAt_S1_re (y x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I) * ((Real.log n : ℝ) : ℂ))
      (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) * ((Real.log n : ℝ) : ℂ)) x := by
  exact HasDerivAt.fun_sum (fun n hn => (hasDerivAt_term_re n (Finset.mem_Icc.mp hn).1 y x).mul_const _)

/-- Derivative of `Mp` along the line `t ↦ t + iy`. -/
private lemma hasDerivAt_Mp (y x : ℝ) :
    HasDerivAt (fun t : ℝ =>
        (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
        - (((t:ℂ) + y*Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I) * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I)))
      ((∑ n ∈ Finset.Icc (1:ℕ) 10,
          -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I)))
        - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (1:ℂ)/(n:ℂ)^((x:ℂ) + y*Complex.I) * ((Real.log n : ℝ) : ℂ))
          + (((x:ℂ) + y*Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) * ((Real.log n : ℝ) : ℂ)))
        + (((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))))) x := by
  have h0 : HasDerivAt (fun t : ℝ => ((t:ℂ))) (1:ℂ) x := by
    convert Complex.ofRealCLM.hasDerivAt using 1
    · ext t; rfl
    · simp
  have hw : HasDerivAt (fun t : ℝ => ((t:ℂ) + y*Complex.I - 1)) 1 x :=
    ((h0.add_const (y*Complex.I)).sub_const 1)
  have hS : HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
      (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I)))) x :=
    HasDerivAt.fun_sum (fun n hn => hasDerivAt_term_re n (Finset.mem_Icc.mp hn).1 y x)
  have hS1 := hasDerivAt_S1_re y x
  have hprod := hw.mul hS1
  have hten : HasDerivAt (fun t : ℝ => (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I)))
      (-((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))) x := by
    have h := hasDerivAt_ten y x
    have hlog : Complex.log (10:ℂ) = ((Real.log 10 : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_log (le_of_lt (by norm_num : (0:ℝ) < 10)))
    rwa [hlog] at h
  have hT : HasDerivAt (fun t : ℝ => ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I)))
      (((Real.log 10 : ℝ) : ℂ) * (-((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I)))) x :=
    hten.const_mul (((Real.log 10 : ℝ) : ℂ))
  have hmain := (hS.sub hprod).sub hT
  have hfun : ((fun t : ℝ => ∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
      - (fun t : ℝ => ((t:ℂ) + y*Complex.I - 1)) * (fun t : ℝ => ∑ n ∈ Finset.Icc (1:ℕ) 10,
            (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I) * ((Real.log n : ℝ) : ℂ))
      - (fun t : ℝ => ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I))))
      =ᶠ[nhds x] (fun t : ℝ => (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I))
        - (((t:ℂ) + y*Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (1:ℂ)/(n:ℂ)^((t:ℂ) + y*Complex.I) * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((t:ℂ) + y*Complex.I))) := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]
    try ring
  exact hmain.congr_of_eventuallyEq hfun |>.congr_deriv (by ring)

/-- `‖Mp'‖ ≤ 18` on the pieces. -/
private lemma norm_deriv_Mp_le (x y : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 6/5)
    (hy : y = 3/2 ∨ y = -(3/2)) :
    ‖(∑ n ∈ Finset.Icc (1:ℕ) 10,
          -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I)))
        - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (1:ℂ)/(n:ℂ)^((x:ℂ) + y*Complex.I) * ((Real.log n : ℝ) : ℂ))
          + (((x:ℂ) + y*Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) * ((Real.log n : ℝ) : ℂ)))
        + (((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((x:ℂ) + y*Complex.I))))‖
      ≤ 18 := by
  set u : ℂ := (x:ℂ) + y*Complex.I with hu
  have hure : u.re = x := by simp [hu]
  have huim : u.im = y := by simp [hu]
  have hn1 : ‖u - 1‖ ≤ 1.52 :=
    norm_sub_one_le (u := u) (by rw [hure]; linarith) (by rw [hure]; linarith)
      (by rw [huim]; exact hy)
  have hlog10 : ‖((Real.log 10 : ℝ) : ℂ)‖ ≤ 2.31 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have h := log_bounds_10.2
    linarith
  have hA : ‖∑ n ∈ Finset.Icc (1:ℕ) 10,
      -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)‖ ≤ 2.7 := by
    have h := norm_sum_log_le_re x y hx1
    have heq : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))
        = -(∑ n ∈ Finset.Icc (1:ℕ) 10,
            ((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      ring
    rw [heq, norm_neg]
    simpa only [hu] using h
  have hB : ‖∑ n ∈ Finset.Icc (1:ℕ) 10,
      (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ)‖ ≤ 2.7 := by
    have h := norm_sum_log_le_re x y hx1
    have heq : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
        = ∑ n ∈ Finset.Icc (1:ℕ) 10,
            ((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      ring
    rw [heq]
    simpa only [hu] using h
  have hC : ‖∑ n ∈ Finset.Icc (1:ℕ) 10,
      (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ)‖ ≤ 4.4 := by
    have h := norm_sum_log_sq_le x y hx1
    have heq : (∑ n ∈ Finset.Icc (1:ℕ) 10,
        (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ))
        = -(∑ n ∈ Finset.Icc (1:ℕ) 10,
            ((Real.log n : ℝ) : ℂ)^2 * (1/(n:ℂ)^u)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      ring
    rw [heq, norm_neg]
    simpa only [hu] using h
  have hten : ‖(10:ℂ)^(1 - u)‖ ≤ 1 := by
    have hbase : ((10:ℂ)) = ((10:ℝ) : ℂ) := by norm_num
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 10)]
    have hre : (1 - u).re = 1 - x := by simp [hure]
    rw [hre]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
      (show 1 - x ≤ 0 by linarith)
    rwa [Real.rpow_zero] at h
  have hlog2 : ‖((Real.log 10 : ℝ) : ℂ) * ((Real.log 10 : ℝ) : ℂ)‖ ≤ 2.31 * 2.31 := by
    rw [norm_mul]
    exact mul_le_mul hlog10 hlog10 (norm_nonneg _) (by norm_num)
  have e1 : ‖(u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
      (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((x:ℂ) + y*Complex.I))) * ((Real.log n : ℝ) : ℂ))‖
      ≤ 1.52 * 4.4 := by
    rw [norm_mul]
    exact mul_le_mul hn1 hC (norm_nonneg _) (by norm_num)
  have e2 : ‖((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - u))‖
      ≤ 2.31 * (2.31 * 1) := by
    rw [norm_mul]
    refine mul_le_mul hlog10 ?_ (norm_nonneg _) (by norm_num)
    rw [norm_mul]
    exact mul_le_mul hlog10 hten (norm_nonneg _) (by norm_num)
  have hstep : ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))
        - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
          + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ)))
        + (((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - u)))‖
      ≤ ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))
          - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
            + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ)))‖
        + ‖((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - u))‖ :=
    norm_add_le _ _
  have hstep2 : ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))
        - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
          + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ)))‖
      ≤ ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))‖
        + ‖(1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
          + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ))‖ :=
    norm_sub_le _ _
  have hstep3 : ‖(1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
        + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ))‖
      ≤ ‖(1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))‖
        + ‖(u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ))‖ :=
    norm_add_le _ _
  have hA' : ‖(1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))‖ ≤ 2.7 := by
    rw [norm_mul, norm_one, one_mul]
    exact hB
  calc ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))
        - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
          + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ)))
        + (((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - u)))‖
      ≤ ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u))
          - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
            + (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
              (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^u)) * ((Real.log n : ℝ) : ℂ)))‖
        + ‖((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - u))‖ := hstep
    _ ≤ 2.7 + (2.7 + 1.52 * 4.4) + 2.31 * (2.31 * 1) := by
        linarith [hstep2, hstep3, hA, hA', e1, e2]
    _ ≤ 18 := by norm_num



/-- `Mp` is `18`-Lipschitz along each of the two pieces, ordered version. -/
private lemma main_prime_lip_ordered (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6/5)
    (hb1 : 1 ≤ b.re) (hb2 : b.re ≤ 6/5) (him : a.im = b.im)
    (hy : a.im = 3/2 ∨ a.im = -(3/2)) (hle : a.re ≤ b.re) :
    ‖((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^a)
        - (a-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^a * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-a)) -
      ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^b)
        - (b-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^b * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-b))‖ ≤ 18 * ‖a - b‖ := by
  rw [him] at hy
  set F : ℝ → ℂ := fun t : ℝ => (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^((t:ℂ) + b.im*Complex.I))
      - (((t:ℂ) + b.im*Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
          (1:ℂ)/(n:ℂ)^((t:ℂ) + b.im*Complex.I) * ((Real.log n : ℝ) : ℂ))
      - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((t:ℂ) + b.im*Complex.I)) with hF
  set G : ℝ → ℂ := fun t : ℝ =>
      (∑ n ∈ Finset.Icc (1:ℕ) 10, -((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((t:ℂ) + b.im*Complex.I)))
      - ((1 : ℂ) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (1:ℂ)/(n:ℂ)^((t:ℂ) + b.im*Complex.I) * ((Real.log n : ℝ) : ℂ))
        + (((t:ℂ) + b.im*Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10,
            (-((Real.log n : ℝ) : ℂ) * (1/(n:ℂ)^((t:ℂ) + b.im*Complex.I))) * ((Real.log n : ℝ) : ℂ)))
      + (((Real.log 10 : ℝ) : ℂ) * (((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - ((t:ℂ) + b.im*Complex.I)))) with hG
  have hseg : ∀ t ∈ Set.Icc a.re b.re, HasDerivWithinAt F (G t) (Set.Icc a.re b.re) t := by
    intro t ht
    exact (hasDerivAt_Mp b.im t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a.re b.re, ‖G t‖ ≤ 18 := by
    intro t ht
    exact norm_deriv_Mp_le t b.im (le_trans ha1 ht.1) (le_trans (le_of_lt ht.2) hb2) hy
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := G) (C := 18)
    hseg hbound b.re ⟨hle, le_refl _⟩
  have hb' : b = ((b.re:ℂ) + b.im*Complex.I) := by
    apply Complex.ext <;> simp
  have ha' : a = ((a.re:ℂ) + b.im*Complex.I) := by
    apply Complex.ext <;> simp [him]
  have hFa : F a.re = ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^a)
        - (a-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^a * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-a)) := by
    simp only [hF]
    conv_rhs => rw [ha']
  have hFb : F b.re = ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^b)
        - (b-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^b * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-b)) := by
    simp only [hF]
    conv_rhs => rw [hb']
  have hdist : ‖a - b‖ = b.re - a.re := by
    have hd : a - b = ((a.re - b.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [← hFa, ← hFb, norm_sub_rev, hdist]
  exact hmain

/-- `Mp` is `18`-Lipschitz along each of the two pieces. -/
private lemma main_prime_lip (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6/5) (hb1 : 1 ≤ b.re)
    (hb2 : b.re ≤ 6/5) (him : a.im = b.im) (hy : a.im = 3/2 ∨ a.im = -(3/2)) :
    ‖((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^a)
        - (a-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^a * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-a)) -
      ((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^b)
        - (b-1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^b * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-b))‖ ≤ 18 * ‖a - b‖ := by
  rcases le_total a.re b.re with hle | hle
  · exact main_prime_lip_ordered a b ha1 ha2 hb1 hb2 him hy hle
  · have h := main_prime_lip_ordered b a hb1 hb2 ha1 ha2 him.symm (by rw [← him]; exact hy) hle
    rw [norm_sub_rev a b, norm_sub_rev]
    exact h


private lemma mul_bounds_bridge (p l pl pu ll lu : ℝ) (h1 : pl ≤ p) (h2 : p ≤ pu) (h3 : ll ≤ l)
    (h4 : l ≤ lu) (h5 : 0 ≤ ll) (h6 : pl ≤ 0) (h7 : 0 ≤ pu) :
    pl * lu ≤ p * l ∧ p * l ≤ pu * lu := by
  constructor
  · have h1' : pl * lu ≤ pl * l := mul_le_mul_of_nonpos_left h4 h6
    have h2' : pl * l ≤ p * l := mul_le_mul_of_nonneg_right h1 (le_trans h5 h3)
    linarith
  · have h1' : p * l ≤ pu * l := mul_le_mul_of_nonneg_right h2 (le_trans h5 h3)
    have h2' : pu * l ≤ pu * lu := mul_le_mul_of_nonneg_left h4 h7
    linarith

private lemma mul_bounds_bridge_neg (p l pl pu ll lu : ℝ) (h1 : pl ≤ p) (h2 : p ≤ pu) (h3 : ll ≤ l)
    (h4 : l ≤ lu) (h5 : 0 ≤ ll) (h7 : pu ≤ 0) :
    pl * lu ≤ p * l ∧ p * l ≤ pu * ll := by
  constructor
  · have h1' : pl * lu ≤ pl * l := mul_le_mul_of_nonpos_left h4 (le_trans h1 (le_trans h2 h7))
    have h2' : pl * l ≤ p * l := mul_le_mul_of_nonneg_right h1 (le_trans h5 h3)
    linarith
  · have h1' : p * l ≤ pu * l := mul_le_mul_of_nonneg_right h2 (le_trans h5 h3)
    have h2' : pu * l ≤ pu * ll := mul_le_mul_of_nonpos_left h3 h7
    linarith

/-! ### The log-weighted sum `∑ n^{-u} log n` at `u = 11/10 + 3i/2` -/

private lemma S1term_re (n : ℕ) (hn : 1 ≤ n) :
    ((1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re
      = (n:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log n) * Real.log n := by
  simp only [Complex.mul_re, cpow_inv_re n hn (11/10) (3/2), cpow_inv_im n hn (11/10) (3/2),
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  try ring

private lemma S1term_im (n : ℕ) (hn : 1 ≤ n) :
    ((1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im
      = -((n:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log n) * Real.log n) := by
  simp only [Complex.mul_im, cpow_inv_re n hn (11/10) (3/2), cpow_inv_im n hn (11/10) (3/2),
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_add]
  try ring

private lemma S1t_re_2 :
    (4/25 : ℝ) ≤ (2:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 2) * Real.log 2 ∧ (2:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 2) * Real.log 2 ≤ (17/100 : ℝ) := by
  have hq := p_bounds_2_2
  have hc := cos_bounds_2
  have hl := log_bounds_2
  have hc' : (505479/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 2) ∧ Real.cos ((3/2) * Real.log 2) ≤ (507479/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((2:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 2)) (116629/250000) (466517/1000000) (505479/1000000) (507479/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((2:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 2)) (Real.log 2) (58953510291/250000000000) (236747580643/1000000000000) (693147/1000000) (173287/250000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_3 :
    (-3/100 : ℝ) ≤ (3:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 3) * Real.log 3 ∧ (3:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 3) * Real.log 3 ≤ (-1/50 : ℝ) := by
  have hq := p_bounds_3_2
  have hc := cos_bounds_3
  have hl := log_bounds_3
  have hc' : (-78027/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 3) ∧ Real.cos ((3/2) * Real.log 3) ≤ (-76027/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((3:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 3)) (74663/250000) (298653/1000000) (-78027/1000000) (-76027/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((3:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 3)) (Real.log 3) (-23302997631/1000000000000) (-5676403901/250000000000) (274653/250000) (1098613/1000000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_4 :
    (-3/20 : ℝ) ≤ (4:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 4) * Real.log 4 ∧ (4:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 4) * Real.log 4 ≤ (-7/50 : ℝ) := by
  have hq := p_bounds_4_2
  have hc := cos_bounds_4
  have hl := log_bounds_4
  have hc' : (-243979/500000 : ℝ) ≤ Real.cos ((3/2) * Real.log 4) ∧ Real.cos ((3/2) * Real.log 4) ≤ (-242979/500000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((4:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 4)) (217637/1000000) (108819/500000) (-243979/500000) (-242979/500000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((4:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 4)) (Real.log 4) (-26549550801/250000000000) (-52881220623/500000000000) (693147/500000) (277259/200000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_5 :
    (-21/100 : ℝ) ≤ (5:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 5) * Real.log 5 ∧ (5:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 5) * Real.log 5 ≤ (-1/5 : ℝ) := by
  have hq := p_bounds_5_2
  have hc := cos_bounds_5
  have hl := log_bounds_5
  have hc' : (-186961/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 5) ∧ Real.cos ((3/2) * Real.log 5) ≤ (-186461/250000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((5:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 5)) (170267/1000000) (170269/1000000) (-186961/250000) (-186461/250000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((5:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 5)) (Real.log 5) (-31833662509/250000000000) (-31748155087/250000000000) (1609437/1000000) (804719/500000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_6 :
    (-23/100 : ℝ) ≤ (6:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 6) * Real.log 6 ∧ (6:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 6) * Real.log 6 ≤ (-11/50 : ℝ) := by
  have hq := p_bounds_6_2
  have hc := cos_bounds_6
  have hl := log_bounds_6
  have hc' : (-899703/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 6) ∧ Real.cos ((3/2) * Real.log 6) ≤ (-897703/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((6:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 6)) (69663/500000) (139327/1000000) (-899703/1000000) (-897703/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((6:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 6)) (Real.log 6) (-125352919881/1000000000000) (-62536684089/500000000000) (1791759/1000000) (22397/12500) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_7 :
    (-23/100 : ℝ) ≤ (7:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 7) * Real.log 7 ∧ (7:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 7) * Real.log 7 ≤ (-11/50 : ℝ) := by
  have hq := p_bounds_7_2
  have hc := cos_bounds_7
  have hl := log_bounds_7
  have hc' : (-244071/250000 : ℝ) ≤ Real.cos ((3/2) * Real.log 7) ∧ Real.cos ((3/2) * Real.log 7) ≤ (-243571/250000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((7:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 7)) (23519/200000) (29399/250000) (-244071/250000) (-243571/250000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((7:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 7)) (Real.log 7) (-7175443329/62500000000) (-5728546349/50000000000) (194591/100000) (1945911/1000000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_8 :
    (-11/50 : ℝ) ≤ (8:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 8) * Real.log 8 ∧ (8:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 8) * Real.log 8 ≤ (-21/100 : ℝ) := by
  have hq := p_bounds_8_2
  have hc := cos_bounds_8
  have hl := log_bounds_8
  have hc' : (-1000747/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 8) ∧ Real.cos ((3/2) * Real.log 8) ≤ (-998747/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((8:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 8)) (101531/1000000) (25383/250000) (-1000747/1000000) (-998747/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((8:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 8)) (Real.log 8) (-25401961101/250000000000) (-101403781657/1000000000000) (2079441/1000000) (1039721/500000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_9 :
    (-1/5 : ℝ) ≤ (9:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 9) * Real.log 9 ∧ (9:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 9) * Real.log 9 ≤ (-19/100 : ℝ) := by
  have hq := p_bounds_9_2
  have hc := cos_bounds_9
  have hl := log_bounds_9
  have hc' : (-989133/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 9) ∧ Real.cos ((3/2) * Real.log 9) ≤ (-987133/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((9:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 9)) (89193/1000000) (44597/500000) (-989133/1000000) (-987133/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((9:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 9)) (Real.log 9) (-44112364401/500000000000) (-88045353669/1000000000000) (274653/125000) (87889/40000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_re_10 :
    (-9/50 : ℝ) ≤ (10:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 10) * Real.log 10 ∧ (10:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 10) * Real.log 10 ≤ (-17/100 : ℝ) := by
  have hq := p_bounds_10_2
  have hc := cos_bounds_10
  have hl := log_bounds_10
  have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧ Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((10:ℝ)^(-(11/10:ℝ))) (Real.cos ((3/2) * Real.log 10)) (9929/125000) (79433/1000000) (-952657/1000000) (-950657/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((10:ℝ)^(-(11/10:ℝ))) * Real.cos ((3/2) * Real.log 10)) (Real.log 10) (-75672403481/1000000000000) (-9439073353/125000000000) (460517/200000) (1151293/500000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_2 :
    (-7/25 : ℝ) ≤ -((2:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 2) * Real.log 2) ∧ -((2:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 2) * Real.log 2) ≤ (-27/100 : ℝ) := by
  have hq := p_bounds_2_2
  have hc := sin_bounds_2
  have hl := log_bounds_2
  have hc' : (215313/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 2) ∧ Real.sin ((3/2) * Real.log 2) ≤ (215813/250000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((2:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 2)) (116629/250000) (466517/1000000) (215313/250000) (215813/250000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((2:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 2)) (Real.log 2) (25111739877/62500000000) (100680433321/250000000000) (693147/1000000) (173287/250000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_3 :
    (-33/100 : ℝ) ≤ -((3:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 3) * Real.log 3) ∧ -((3:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 3) * Real.log 3) ≤ (-8/25 : ℝ) := by
  have hq := p_bounds_3_2
  have hc := sin_bounds_3
  have hl := log_bounds_3
  have hc' : (996029/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 3) ∧ Real.sin ((3/2) * Real.log 3) ≤ (998029/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((3:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 3)) (74663/250000) (298653/1000000) (996029/1000000) (998029/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((3:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 3)) (Real.log 3) (74366513227/250000000000) (298064354937/1000000000000) (274653/250000) (1098613/1000000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_4 :
    (-27/100 : ℝ) ≤ -((4:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 4) * Real.log 4) ∧ -((4:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 4) * Real.log 4) ≤ (-13/50 : ℝ) := by
  have hq := p_bounds_4_2
  have hc := sin_bounds_4
  have hl := log_bounds_4
  have hc' : (34897/40000 : ℝ) ≤ Real.sin ((3/2) * Real.log 4) ∧ Real.sin ((3/2) * Real.log 4) ≤ (34977/40000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((4:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 4)) (217637/1000000) (108819/500000) (34897/40000) (34977/40000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((4:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 4)) (Real.log 4) (7594878389/40000000000) (3806162163/20000000000) (693147/500000) (277259/200000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_5 :
    (-19/100 : ℝ) ≤ -((5:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 5) * Real.log 5) ∧ -((5:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 5) * Real.log 5) ≤ (-9/50 : ℝ) := by
  have hq := p_bounds_5_2
  have hc := sin_bounds_5
  have hl := log_bounds_5
  have hc' : (663999/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 5) ∧ Real.sin ((3/2) * Real.log 5) ≤ (665999/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((5:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 5)) (170267/1000000) (170269/1000000) (663999/1000000) (665999/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((5:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 5)) (Real.log 5) (113057117733/1000000000000) (113398983731/1000000000000) (1609437/1000000) (804719/500000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_6 :
    (-11/100 : ℝ) ≤ -((6:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 6) * Real.log 6) ∧ -((6:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 6) * Real.log 6) ≤ (-1/10 : ℝ) := by
  have hq := p_bounds_6_2
  have hc := sin_bounds_6
  have hl := log_bounds_6
  have hc' : (437557/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 6) ∧ Real.sin ((3/2) * Real.log 6) ≤ (439557/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((6:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 6)) (69663/500000) (139327/1000000) (437557/1000000) (439557/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((6:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 6)) (Real.log 6) (30481533291/500000000000) (61242158139/1000000000000) (1791759/1000000) (22397/12500) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_7 :
    (-3/50 : ℝ) ≤ -((7:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 7) * Real.log 7) ∧ -((7:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 7) * Real.log 7) ≤ (-1/20 : ℝ) := by
  have hq := p_bounds_7_2
  have hc := sin_bounds_7
  have hl := log_bounds_7
  have hc' : (109977/500000 : ℝ) ≤ Real.sin ((3/2) * Real.log 7) ∧ Real.sin ((3/2) * Real.log 7) ≤ (110977/500000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((7:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 7)) (23519/200000) (29399/250000) (109977/500000) (110977/500000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((7:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 7)) (Real.log 7) (2586549063/100000000000) (3262612823/125000000000) (194591/100000) (1945911/1000000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_8 :
    (-1/100 : ℝ) ≤ -((8:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 8) * Real.log 8) ∧ -((8:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 8) * Real.log 8) ≤ (0/1 : ℝ) := by
  have hq := p_bounds_8_2
  have hc := sin_bounds_8
  have hl := log_bounds_8
  have hc' : (2149/100000 : ℝ) ≤ Real.sin ((3/2) * Real.log 8) ∧ Real.sin ((3/2) * Real.log 8) ≤ (2349/100000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_pos ((8:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 8)) (101531/1000000) (25383/250000) (2149/100000) (2349/100000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm := mul_bounds_pos (((8:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 8)) (Real.log 8) (218190119/100000000000) (59624667/25000000000) (2079441/1000000) (1039721/500000) (by linarith [hqc.1]) (by linarith [hqc.2]) (by norm_num) hl.1 hl.2 (by norm_num)
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_9 :
    (1/50 : ℝ) ≤ -((9:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 9) * Real.log 9) ∧ -((9:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 9) * Real.log 9) ≤ (1/25 : ℝ) := by
  have hq := p_bounds_9_2
  have hc := sin_bounds_9
  have hl := log_bounds_9
  have hc' : (-154599/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 9) ∧ Real.sin ((3/2) * Real.log 9) ≤ (-152599/1000000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((9:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 9)) (89193/1000000) (44597/500000) (-154599/1000000) (-152599/1000000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((9:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 9)) (Real.log 9) (-6894651603/500000000000) (-13610762607/1000000000000) (274653/125000) (87889/40000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1t_im_10 :
    (1/20 : ℝ) ≤ -((10:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 10) * Real.log 10) ∧ -((10:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 10) * Real.log 10) ≤ (3/50 : ℝ) := by
  have hq := p_bounds_10_2
  have hc := sin_bounds_10
  have hl := log_bounds_10
  have hc' : (-77041/250000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧ Real.sin ((3/2) * Real.log 10) ≤ (-76541/250000 : ℝ) := by
    have h0 := abs_le.mp hc
    constructor <;> linarith
  have hqc := mul_bounds_neg ((10:ℝ)^(-(11/10:ℝ))) (Real.sin ((3/2) * Real.log 10)) (9929/125000) (79433/1000000) (-77041/250000) (-76541/250000) hq.1 hq.2 (by norm_num) hc'.1 hc'.2 (by linarith [hc'.2])
  have hm := mul_bounds_bridge_neg (((10:ℝ)^(-(11/10:ℝ))) * Real.sin ((3/2) * Real.log 10)) (Real.log 10) (-6119597753/250000000000) (-759975589/31250000000) (460517/200000) (1151293/500000) (by linarith [hqc.1]) (by linarith [hqc.2]) hl.1 hl.2 (by norm_num) (by linarith [hqc.2])
  constructor <;> linarith [hm.1, hm.2]

private lemma S1_pos_re :
    ((-129/100 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re ∧ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re ≤ (-6/5 : ℝ)) := by
  have h1 : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re = ∑ n ∈ Finset.Icc (1:ℕ) 10,
      ((n:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log n) * Real.log n) := by
    have hsplit : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re = ∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re := by
      simpa using map_sum Complex.reCLM (fun n => (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)) (Finset.Icc (1:ℕ) 10)
    rw [hsplit]
    exact Finset.sum_congr rfl (fun n hn => S1term_re n (Finset.mem_Icc.mp hn).1)
  rw [h1]
  have e1 : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((n:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log n) * Real.log n)) = ((1:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 1) * Real.log 1) + ((2:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 2) * Real.log 2) + ((3:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 3) * Real.log 3) + ((4:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 4) * Real.log 4) + ((5:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 5) * Real.log 5) + ((6:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 6) * Real.log 6) + ((7:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 7) * Real.log 7) + ((8:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 8) * Real.log 8) + ((9:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 9) * Real.log 9) + ((10:ℝ)^(-(11/10:ℝ)) * Real.cos ((3/2) * Real.log 10) * Real.log 10) := by
    have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  rw [e1]
  simp only [Real.log_one, mul_zero, add_zero]
  exact ⟨by linarith [S1t_re_2.1, S1t_re_3.1, S1t_re_4.1, S1t_re_5.1, S1t_re_6.1, S1t_re_7.1,
      S1t_re_8.1, S1t_re_9.1, S1t_re_10.1],
    by linarith [S1t_re_2.2, S1t_re_3.2, S1t_re_4.2, S1t_re_5.2, S1t_re_6.2, S1t_re_7.2,
      S1t_re_8.2, S1t_re_9.2, S1t_re_10.2]⟩

private lemma S1_pos_im :
    ((-59/50 : ℝ) ≤ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im ∧ (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im ≤ (-27/25 : ℝ)) := by
  have h2 : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im = ∑ n ∈ Finset.Icc (1:ℕ) 10,
      (-((n:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log n) * Real.log n)) := by
    have hsplit : (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im = ∑ n ∈ Finset.Icc (1:ℕ) 10,
        ((1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im := by
      simpa using map_sum Complex.imCLM (fun n => (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)) (Finset.Icc (1:ℕ) 10)
    rw [hsplit]
    exact Finset.sum_congr rfl (fun n hn => S1term_im n (Finset.mem_Icc.mp hn).1)
  rw [h2]
  have e2 : (∑ n ∈ Finset.Icc (1:ℕ) 10, (-((n:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log n) * Real.log n))) = (-((1:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 1) * Real.log 1)) + (-((2:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 2) * Real.log 2)) + (-((3:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 3) * Real.log 3)) + (-((4:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 4) * Real.log 4)) + (-((5:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 5) * Real.log 5)) + (-((6:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 6) * Real.log 6)) + (-((7:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 7) * Real.log 7)) + (-((8:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 8) * Real.log 8)) + (-((9:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 9) * Real.log 9)) + (-((10:ℝ)^(-(11/10:ℝ)) * Real.sin ((3/2) * Real.log 10) * Real.log 10)) := by
    have hIcc : (Finset.Icc (1:ℕ) 10) = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc]; norm_num [Finset.sum_insert]; ring
  rw [e2]
  simp only [Real.log_one, mul_zero, add_zero]
  exact ⟨by linarith [S1t_im_2.1, S1t_im_3.1, S1t_im_4.1, S1t_im_5.1, S1t_im_6.1, S1t_im_7.1,
      S1t_im_8.1, S1t_im_9.1, S1t_im_10.1],
    by linarith [S1t_im_2.2, S1t_im_3.2, S1t_im_4.2, S1t_im_5.2, S1t_im_6.2, S1t_im_7.2,
      S1t_im_8.2, S1t_im_9.2, S1t_im_10.2]⟩


/-- The `y = -3/2` log-weighted sum has the real part of the `y = 3/2` one. -/
private lemma sum1_neg_re :
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) * ((Real.log n : ℝ) : ℂ)).re
      = (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).re := by
  have hsplit : ∀ (w : ℂ), (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^w * ((Real.log n : ℝ) : ℂ)).re
      = ∑ n ∈ Finset.Icc (1:ℕ) 10, ((1:ℂ)/(n:ℂ)^w * ((Real.log n : ℝ) : ℂ)).re := by
    intro w
    simpa using map_sum Complex.reCLM (fun n => (1:ℂ)/(n:ℂ)^w * ((Real.log n : ℝ) : ℂ)) (Finset.Icc (1:ℕ) 10)
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  simp only [Complex.mul_re, cpow_inv_re n hn1 (11/10) (-(3/2)),
    cpow_inv_re n hn1 (11/10) (3/2), cpow_inv_im n hn1 (11/10) (-(3/2)),
    cpow_inv_im n hn1 (11/10) (3/2), Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  have harg : (-(3/2) * Real.log (n:ℝ)) = -((3/2) * Real.log (n:ℝ)) := by ring
  rw [harg, Real.cos_neg]

/-- The `y = -3/2` log-weighted sum has the negated imaginary part. -/
private lemma sum1_neg_im :
    (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) * ((Real.log n : ℝ) : ℂ)).im
      = -((∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im) := by
  have hsplit : ∀ (w : ℂ), (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^w * ((Real.log n : ℝ) : ℂ)).im
      = ∑ n ∈ Finset.Icc (1:ℕ) 10, ((1:ℂ)/(n:ℂ)^w * ((Real.log n : ℝ) : ℂ)).im := by
    intro w
    simpa using map_sum Complex.imCLM (fun n => (1:ℂ)/(n:ℂ)^w * ((Real.log n : ℝ) : ℂ)) (Finset.Icc (1:ℕ) 10)
  rw [hsplit, hsplit]
  have hcongr : (∑ n ∈ Finset.Icc (1:ℕ) 10, ((1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) * ((Real.log n : ℝ) : ℂ)).im)
      = ∑ n ∈ Finset.Icc (1:ℕ) 10, -(((1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)).im) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    simp only [Complex.mul_im, cpow_inv_re n hn1 (11/10) (-(3/2)),
      cpow_inv_re n hn1 (11/10) (3/2), cpow_inv_im n hn1 (11/10) (-(3/2)),
      cpow_inv_im n hn1 (11/10) (3/2), Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero, zero_add]
    have harg : (-(3/2) * Real.log (n:ℝ)) = -((3/2) * Real.log (n:ℝ)) := by ring
    rw [harg, Real.sin_neg]
    ring
  rw [hcongr, Finset.sum_neg_distrib]



/-- `10^{-1/10}` to seven decimal places, from the log bound and the `exp` Taylor bound. -/
private lemma ten_rpow_neg_tenth :
    (7943277/10000000 : ℝ) ≤ (10:ℝ)^(-(1/10:ℝ)) ∧
      (10:ℝ)^(-(1/10:ℝ)) ≤ (7943285/10000000 : ℝ) := by
  have hl := log_bounds_10
  have hpt : (0:ℝ) < 10 := by norm_num
  have e1 : Real.exp (-(1/10) * (2302586/1000000 : ℝ)) ≤ (10:ℝ)^(-(1/10:ℝ)) := by
    rw [Real.rpow_def_of_pos hpt]
    exact Real.exp_le_exp.mpr (by nlinarith [hl.2])
  have e2 : (10:ℝ)^(-(1/10:ℝ)) ≤ Real.exp (-(1/10) * (2302585/1000000 : ℝ)) := by
    rw [Real.rpow_def_of_pos hpt]
    exact Real.exp_le_exp.mpr (by nlinarith [hl.1])
  have b1 := exp12 (-(1/10) * (2302586/1000000 : ℝ)) (by norm_num)
  have b2 := exp12 (-(1/10) * (2302585/1000000 : ℝ)) (by norm_num)
  have hp1 : (7943277/10000000 : ℝ) + 1/100000000 ≤ (1 + (-(1/10) * (2302586/1000000 : ℝ)) + (-(1/10) * (2302586/1000000 : ℝ))^2/2 + (-(1/10) * (2302586/1000000 : ℝ))^3/6 + (-(1/10) * (2302586/1000000 : ℝ))^4/24 + (-(1/10) * (2302586/1000000 : ℝ))^5/120 + (-(1/10) * (2302586/1000000 : ℝ))^6/720 + (-(1/10) * (2302586/1000000 : ℝ))^7/5040 + (-(1/10) * (2302586/1000000 : ℝ))^8/40320 + (-(1/10) * (2302586/1000000 : ℝ))^9/362880 + (-(1/10) * (2302586/1000000 : ℝ))^10/3628800 + (-(1/10) * (2302586/1000000 : ℝ))^11/39916800) := by norm_num
  have hp2 : (1 + (-(1/10) * (2302585/1000000 : ℝ)) + (-(1/10) * (2302585/1000000 : ℝ))^2/2 + (-(1/10) * (2302585/1000000 : ℝ))^3/6 + (-(1/10) * (2302585/1000000 : ℝ))^4/24 + (-(1/10) * (2302585/1000000 : ℝ))^5/120 + (-(1/10) * (2302585/1000000 : ℝ))^6/720 + (-(1/10) * (2302585/1000000 : ℝ))^7/5040 + (-(1/10) * (2302585/1000000 : ℝ))^8/40320 + (-(1/10) * (2302585/1000000 : ℝ))^9/362880 + (-(1/10) * (2302585/1000000 : ℝ))^10/3628800 + (-(1/10) * (2302585/1000000 : ℝ))^11/39916800) ≤ (7943285/10000000 : ℝ) - 1/100000000 := by norm_num
  constructor
  · have h := (abs_le.mp b1).1
    linarith
  · have h := (abs_le.mp b2).2
    linarith

/-- `Z = 10^{1-u}` at `u = 11/10 + 3i/2`. -/
private lemma Z_pos_bounds :
    (-756723/1000000 : ℝ) ≤ ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ∧
    ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).re ≤ (-755133/1000000 : ℝ) ∧
    (243194/1000000 : ℝ) ≤ ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ∧
    ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))).im ≤ (244785/1000000 : ℝ) := by
  have hbase : ((10:ℂ)) = ((10:ℝ) : ℂ) := by norm_num
  have h1 : (1:ℂ) - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) = (((-1/10 : ℝ)) : ℂ) + (((-(3/2) : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> norm_num
  obtain ⟨hA1, hA2⟩ := ten_rpow_neg_tenth
  have hA2' : (10:ℝ)^(-(1/10:ℝ)) ≤ 7943285/10000000 := hA2
  have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
      Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
    have h0 := abs_le.mp cos_bounds_10
    constructor <;> linarith
  have hs' : (-308164/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
      Real.sin ((3/2) * Real.log 10) ≤ (-306164/1000000 : ℝ) := by
    have h0 := abs_le.mp sin_bounds_10
    constructor <;> linarith
  have hm1 := mul_bounds_neg ((10:ℝ)^(-(1/10:ℝ))) (Real.cos ((3/2) * Real.log 10))
    (7943277/10000000) (7943285/10000000) (-952657/1000000) (-950657/1000000)
    hA1 hA2' (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm2 := mul_bounds_pos ((10:ℝ)^(-(1/10:ℝ))) (-(Real.sin ((3/2) * Real.log 10)))
    (7943277/10000000) (7943285/10000000) (306164/1000000) (308164/1000000)
    hA1 hA2' (by norm_num) (by linarith [hs'.1, hs'.2]) (by linarith [hs'.2]) (by norm_num)
  have harg : (-(3/2) * Real.log 10) = -((3/2) * Real.log 10) := by ring
  have hre := cpow_re_real 10 (by norm_num) (-1/10) (-(3/2))
  have him := cpow_im_real 10 (by norm_num) (-1/10) (-(3/2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbase, h1, hre, harg, Real.cos_neg]; linarith [hm1.1]
  · rw [hbase, h1, hre, harg, Real.cos_neg]; linarith [hm1.2]
  · rw [hbase, h1, him, harg, Real.sin_neg]; linarith [hm2.1]
  · rw [hbase, h1, him, harg, Real.sin_neg]; linarith [hm2.2]

/-- `Z = 10^{1-u}` at `u = 11/10 - 3i/2`. -/
private lemma Z_neg_bounds :
    (-756723/1000000 : ℝ) ≤ ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)))).re ∧
    ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)))).re ≤ (-755133/1000000 : ℝ) ∧
    (-244785/1000000 : ℝ) ≤ ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)))).im ∧
    ((10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)))).im ≤ (-243194/1000000 : ℝ) := by
  have hbase : ((10:ℂ)) = ((10:ℝ) : ℂ) := by norm_num
  have h1 : (1:ℂ) - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) = (((-1/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> norm_num
  obtain ⟨hA1, hA2⟩ := ten_rpow_neg_tenth
  have hA2' : (10:ℝ)^(-(1/10:ℝ)) ≤ 7943285/10000000 := hA2
  have hc' : (-952657/1000000 : ℝ) ≤ Real.cos ((3/2) * Real.log 10) ∧
      Real.cos ((3/2) * Real.log 10) ≤ (-950657/1000000 : ℝ) := by
    have h0 := abs_le.mp cos_bounds_10
    constructor <;> linarith
  have hs' : (-308164/1000000 : ℝ) ≤ Real.sin ((3/2) * Real.log 10) ∧
      Real.sin ((3/2) * Real.log 10) ≤ (-306164/1000000 : ℝ) := by
    have h0 := abs_le.mp sin_bounds_10
    constructor <;> linarith
  have hm1 := mul_bounds_neg ((10:ℝ)^(-(1/10:ℝ))) (Real.cos ((3/2) * Real.log 10))
    (7943277/10000000) (7943285/10000000) (-952657/1000000) (-950657/1000000)
    hA1 hA2' (by norm_num) hc'.1 hc'.2 (by norm_num)
  have hm2 := mul_bounds_neg ((10:ℝ)^(-(1/10:ℝ))) (Real.sin ((3/2) * Real.log 10))
    (7943277/10000000) (7943285/10000000) (-308164/1000000) (-306164/1000000)
    hA1 hA2' (by norm_num) hs'.1 hs'.2 (by norm_num)
  have hre := cpow_re_real 10 (by norm_num) (-1/10) (3/2)
  have him := cpow_im_real 10 (by norm_num) (-1/10) (3/2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbase, h1, hre]; linarith [hm1.1]
  · rw [hbase, h1, hre]; linarith [hm1.2]
  · rw [hbase, h1, him]; linarith [hm2.1]
  · rw [hbase, h1, him]; linarith [hm2.2]


/-! ### The two evaluations of `Mp` -/

set_option maxHeartbeats 1000000 in
private lemma Mp_at_pos : ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) - ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)) - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I))‖ ≤ 2 := by
  set S0 : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) with hS0
  set S1 : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)) with hS1
  set Z : ℂ := (10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I)) with hZ
  have hS0b : (591/1250 : ℝ) ≤ S0.re ∧ S0.re ≤ 4771/10000 ∧
      (-10567/10000 : ℝ) ≤ S0.im ∧ S0.im ≤ -2631/2500 := by
    have h := are_aim_2
    have hcast : (((1 + ((2:ℕ):ℝ)/20 : ℝ)) : ℂ) = (((11:ℝ)/10 : ℝ) : ℂ) := by norm_num
    simpa only [hcast, hS0] using h
  have hS1re : (-129/100 : ℝ) ≤ S1.re ∧ S1.re ≤ -6/5 := by
    simpa only [hS1] using S1_pos_re
  have hS1im : (-59/50 : ℝ) ≤ S1.im ∧ S1.im ≤ -27/25 := by
    simpa only [hS1] using S1_pos_im
  have hZb : (-756723/1000000 : ℝ) ≤ Z.re ∧ Z.re ≤ -755133/1000000 ∧
      (243194/1000000 : ℝ) ≤ Z.im ∧ Z.im ≤ 244785/1000000 := by
    simpa only [hZ] using Z_pos_bounds
  have hU1 : ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1).re = 1/10 := by simp <;> norm_num
  have hU2 : ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1).im = 3/2 := by simp <;> norm_num
  have hLre : (((Real.log 10 : ℝ) : ℂ)).re = Real.log 10 ∧ (((Real.log 10 : ℝ) : ℂ)).im = 0 :=
    ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  have hmpre : (S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).re
      = S0.re - (1/10 * S1.re - 3/2 * S1.im) - Real.log 10 * Z.re := by
    simp only [Complex.sub_re, Complex.mul_re, hU1, hU2, hLre.1, hLre.2, mul_zero, sub_zero]
    ring
  have hmpim : (S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).im
      = S0.im - (1/10 * S1.im + 3/2 * S1.re) - Real.log 10 * Z.im := by
    simp only [Complex.sub_im, Complex.mul_im, hU1, hU2, hLre.1, hLre.2, mul_zero, add_zero]
    ring
  have hL : (460517/200000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 1151293/500000 := log_bounds_10
  have hLZre : (-1743/1000 : ℝ) ≤ Real.log 10 * Z.re ∧ Real.log 10 * Z.re ≤ -1738/1000 := by
    have this := mul_bounds_neg (Real.log 10) Z.re (460517/200000) (1151293/500000)
      (-756723/1000000) (-755133/1000000) hL.1 hL.2 (by norm_num) hZb.1 hZb.2.1 (by norm_num)
    constructor <;> linarith [this.1, this.2]
  have hLZim : (559/1000 : ℝ) ≤ Real.log 10 * Z.im ∧ Real.log 10 * Z.im ≤ 564/1000 := by
    have this := mul_bounds_pos (Real.log 10) Z.im (460517/200000) (1151293/500000)
      (243194/1000000) (244785/1000000) hL.1 hL.2 (by norm_num) hZb.2.2.1 hZb.2.2.2 (by norm_num)
    constructor <;> linarith [this.1, this.2]
  have hX1 : (1/10) * S1.re - (3/2) * S1.im ≤ 165/100 := by linarith [hS1re.1, hS1re.2]
  have hX2 : (1/10) * S1.re - (3/2) * S1.im ≥ 149/100 := by linarith [hS1re.1, hS1re.2]
  have hY1 : (1/10) * S1.im + (3/2) * S1.re ≤ -190/100 := by linarith [hS1im.1, hS1im.2]
  have hY2 : (1/10) * S1.im + (3/2) * S1.re ≥ -206/100 := by linarith [hS1im.1, hS1im.2]
  have hre : |(S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).re| ≤ 7/5 := by
    rw [hmpre, abs_le]
    constructor
    · linarith [hS0b.1, hX1, hLZre.1]
    · linarith [hS0b.2.1, hX2, hLZre.2]
  have him : |(S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).im| ≤ 7/5 := by
    rw [hmpim, abs_le]
    constructor
    · linarith [hS0b.2.2.2, hY2, hLZim.2]
    · linarith [hS0b.2.2.1, hY1, hLZim.1]
  set B : ℂ := S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z with hB
  have hreB : |B.re| ≤ 7/5 := by simpa only [hB] using hre
  have himB : |B.im| ≤ 7/5 := by simpa only [hB] using him
  have hre2 : B.re^2 ≤ 49/25 := by nlinarith [abs_le.mp hreB]
  have him2 : B.im^2 ≤ 49/25 := by nlinarith [abs_le.mp himB]
  have hsq : ‖B‖^2 = B.re^2 + B.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : ‖B‖ ≤ 2 := by nlinarith [norm_nonneg B, hsq]
  simpa only [hB] using h4


set_option maxHeartbeats 1000000 in
private lemma Mp_at_neg : ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ))) - ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) * ((Real.log n : ℝ) : ℂ)) - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)))‖ ≤ 2 := by
  set S0 : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ))) with hS0
  set S1 : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^(((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) * ((Real.log n : ℝ) : ℂ)) with hS1
  set Z : ℂ := (10:ℂ)^(1 - (((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ))) with hZ
  have hS0b : (591/1250 : ℝ) ≤ S0.re ∧ S0.re ≤ 4771/10000 ∧
      (2631/2500 : ℝ) ≤ S0.im ∧ S0.im ≤ 10567/10000 := by
    have h1 := are_aim_2
    have hcast : (((1 + ((2:ℕ):ℝ)/20 : ℝ)) : ℂ) = (((11:ℝ)/10 : ℝ) : ℂ) := by norm_num
    rw [hcast] at h1
    have hr := sum_neg_re 2
    have hi := sum_neg_im 2
    rw [hcast] at hr hi
    simp only [hS0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr]; exact h1.1
    · rw [hr]; exact h1.2.1
    · rw [hi]; linarith [h1.2.2.1, h1.2.2.2]
    · rw [hi]; linarith [h1.2.2.1, h1.2.2.2]
  have hS1re : (-129/100 : ℝ) ≤ S1.re ∧ S1.re ≤ -6/5 := by
    have hr := sum1_neg_re
    have h := S1_pos_re
    simp only [hS1]
    exact ⟨by rw [hr]; exact h.1, by rw [hr]; exact h.2⟩
  have hS1im : (27/25 : ℝ) ≤ S1.im ∧ S1.im ≤ 59/50 := by
    have hi := sum1_neg_im
    have h := S1_pos_im
    simp only [hS1]
    refine ⟨?_, ?_⟩
    · rw [hi]; linarith [h.1, h.2]
    · rw [hi]; linarith [h.1, h.2]
  have hZb : (-756723/1000000 : ℝ) ≤ Z.re ∧ Z.re ≤ -755133/1000000 ∧
      (-244785/1000000 : ℝ) ≤ Z.im ∧ Z.im ≤ -243194/1000000 := by
    simpa only [hZ] using Z_neg_bounds
  have hU1 : ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1).re = 1/10 := by simp <;> norm_num
  have hU2 : ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1).im = -(3/2) := by simp <;> norm_num
  have hLre : (((Real.log 10 : ℝ) : ℂ)).re = Real.log 10 ∧ (((Real.log 10 : ℝ) : ℂ)).im = 0 :=
    ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  have hmpre : (S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).re
      = S0.re - (1/10 * S1.re + 3/2 * S1.im) - Real.log 10 * Z.re := by
    simp only [Complex.sub_re, Complex.mul_re, hU1, hU2, hLre.1, hLre.2, mul_zero, sub_zero]
    ring
  have hmpim : (S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).im
      = S0.im - (1/10 * S1.im - 3/2 * S1.re) - Real.log 10 * Z.im := by
    simp only [Complex.sub_im, Complex.mul_im, hU1, hU2, hLre.1, hLre.2, mul_zero, add_zero]
    ring
  have hL : (460517/200000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 1151293/500000 := log_bounds_10
  have hLZre : (-1743/1000 : ℝ) ≤ Real.log 10 * Z.re ∧ Real.log 10 * Z.re ≤ -1738/1000 := by
    have this := mul_bounds_neg (Real.log 10) Z.re (460517/200000) (1151293/500000)
      (-756723/1000000) (-755133/1000000) hL.1 hL.2 (by norm_num) hZb.1 hZb.2.1 (by norm_num)
    constructor <;> linarith [this.1, this.2]
  have hLZim : (-564/1000 : ℝ) ≤ Real.log 10 * Z.im ∧ Real.log 10 * Z.im ≤ -559/1000 := by
    have this := mul_bounds_neg (Real.log 10) Z.im (460517/200000) (1151293/500000)
      (-244785/1000000) (-243194/1000000) hL.1 hL.2 (by norm_num) hZb.2.2.1 hZb.2.2.2 (by norm_num)
    constructor <;> linarith [this.1, this.2]
  have hX1 : (1/10) * S1.re + (3/2) * S1.im ≤ 165/100 := by linarith [hS1re.1, hS1re.2, hS1im.1, hS1im.2]
  have hX2 : (1/10) * S1.re + (3/2) * S1.im ≥ 149/100 := by linarith [hS1re.1, hS1re.2, hS1im.1, hS1im.2]
  have hY1 : (1/10) * S1.im - (3/2) * S1.re ≤ 206/100 := by linarith [hS1re.1, hS1re.2, hS1im.1, hS1im.2]
  have hY2 : (1/10) * S1.im - (3/2) * S1.re ≥ 190/100 := by linarith [hS1re.1, hS1re.2, hS1im.1, hS1im.2]
  have hre : |(S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).re| ≤ 7/5 := by
    rw [hmpre, abs_le]
    constructor
    · linarith [hS0b.1, hX1, hLZre.1]
    · linarith [hS0b.2.1, hX2, hLZre.2]
  have him : |(S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z).im| ≤ 7/5 := by
    rw [hmpim, abs_le]
    constructor
    · linarith [hS0b.2.2.2, hY1, hLZim.2]
    · linarith [hS0b.2.2.1, hY2, hLZim.1]
  set B : ℂ := S0 - ((((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ)) - 1) * S1 - ((Real.log 10 : ℝ) : ℂ) * Z with hB
  have hreB : |B.re| ≤ 7/5 := by simpa only [hB] using hre
  have himB : |B.im| ≤ 7/5 := by simpa only [hB] using him
  have hre2 : B.re^2 ≤ 49/25 := by nlinarith [abs_le.mp hreB]
  have him2 : B.im^2 ≤ 49/25 := by nlinarith [abs_le.mp himB]
  have hsq : ‖B‖^2 = B.re^2 + B.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : ‖B‖ ≤ 2 := by nlinarith [norm_nonneg B, hsq]
  simpa only [hB] using h4

set_option maxHeartbeats 1000000 in
/-- `‖g'‖ ≤ 5` on the two pieces: `‖g'‖ ≤ ‖g' - Mp‖ + ‖Mp - Mp₀‖ + ‖Mp₀‖ ≤ 1 + 18/10 + 2`. -/
private lemma norm_deriv_g_le_five (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (him : u.im = 3/2 ∨ u.im = -(3/2)) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 5 := by
  set M : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u)
      - (u - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^u * ((Real.log n : ℝ) : ℂ))
      - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-u) with hM
  have htail : ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u - M‖ ≤ 1 := by
    simpa only [hM] using deriv_g_sub_main_prime_le h1 h2 him
  have hstep1 : ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖
      ≤ ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u - M‖ + ‖M‖ := by
    have h := norm_add_le (deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u - M) M
    rwa [sub_add_cancel] at h
  rcases him with him | him
  · set P : ℂ := ((((11:ℝ)/10 : ℝ)) : ℂ) + (((3/2 : ℝ)) : ℂ) * Complex.I with hP
    set M₀ : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^P)
        - (P - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^P * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-P) with hM₀
    have hA : ‖M₀‖ ≤ 2 := by
      simpa only [hM₀, hP] using Mp_at_pos
    have hlip : ‖M - M₀‖ ≤ 18 * ‖u - P‖ := by
      simpa only [hM, hM₀, hP] using
        main_prime_lip u P h1 h2 (by simp [hP] <;> norm_num) (by simp [hP] <;> norm_num)
          (by simp [hP, him]) (Or.inl him)
    have hdist : ‖u - P‖ ≤ 1/10 := by
      have hd : u - P = ((u.re - 11/10 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hP, him]
      rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hstep2 : ‖M‖ ≤ ‖M - M₀‖ + ‖M₀‖ := by
      have h := norm_add_le (M - M₀) M₀
      rwa [sub_add_cancel] at h
    have h18 : 18 * ‖u - P‖ ≤ 18/10 := by linarith
    linarith
  · set P : ℂ := ((((11:ℝ)/10 : ℝ)) : ℂ) + ((-(3/2) : ℝ)) * (Complex.I : ℂ) with hP
    set M₀ : ℂ := (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^P)
        - (P - 1) * (∑ n ∈ Finset.Icc (1:ℕ) 10, (1:ℂ)/(n:ℂ)^P * ((Real.log n : ℝ) : ℂ))
        - ((Real.log 10 : ℝ) : ℂ) * (10:ℂ)^(1-P) with hM₀
    have hA : ‖M₀‖ ≤ 2 := by
      simpa only [hM₀, hP] using Mp_at_neg
    have hlip : ‖M - M₀‖ ≤ 18 * ‖u - P‖ := by
      simpa only [hM, hM₀, hP] using
        main_prime_lip u P h1 h2 (by simp [hP] <;> norm_num) (by simp [hP] <;> norm_num)
          (by simp [hP, him]) (Or.inr him)
    have hdist : ‖u - P‖ ≤ 1/10 := by
      have hd : u - P = ((u.re - 11/10 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hP, him]
      rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hstep2 : ‖M‖ ≤ ‖M - M₀‖ + ‖M₀‖ := by
      have h := norm_add_le (M - M₀) M₀
      rwa [sub_add_cancel] at h
    have h18 : 18 * ‖u - P‖ ≤ 18/10 := by linarith
    linarith

/-- Leaf two: `‖g'‖ ≤ 5`, from the two evaluations of `Mp` and the tail bound. -/
theorem norm_deriv_LFunctionTrivChar₁_one_le_near_one_direct (u : ℂ) (h1 : 1 ≤ u.re)
    (h2 : u.re ≤ 6/5) (him : u.im = 3/2 ∨ u.im = -(3/2)) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 5 :=
  norm_deriv_g_le_five u h1 h2 him
/-- LEAF: the upper bound `‖g'(u)‖ ≤ 5` for `g(s) = (s - 1) ζ(s)` on the two short pieces
`1 ≤ Re u ≤ 6/5`, `Im u = ± 3/2`, the numerator step of the target
`border_principal_logDeriv_le_near_one`; MEDIUM: from `g' = ζ + (s - 1) ζ'` and the Euler
Maclaurin formula of Titchmarsh section 2.1 and 4.2 differentiated in `s`, or from Cauchy's
estimate for `g` on a small circle.  mpmath gives the maximum `0.6766`. -/
theorem norm_deriv_LFunctionTrivChar₁_one_le_near_one (u : ℂ) (h1 : 1 ≤ u.re)
    (h2 : u.re ≤ 6 / 5) (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 5 :=
  norm_deriv_LFunctionTrivChar₁_one_le_near_one_direct u h1 h2 him

/-- The border points of the box `[-1/4, 5/4] x [-3/2, 3/2]` with `1 ≤ Re u ≤ 6/5` lie on the
two horizontal sides `Im u = ± 3/2`.  Proved. -/
theorem border_im_of_near_one {u : ℂ}
    (hu : u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ))
    (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5) : u.im = 3 / 2 ∨ u.im = -(3 / 2) := by
  simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff]
    at hu
  rcases hu with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
  · right; rw [h]; norm_num
  · have : u.re = -1/4 := h
    linarith
  · left; rw [h]
  · have : u.re = 5/4 := h
    linarith

/-- The target `SplitPrincipalBorder.border_principal_logDeriv_le_near_one`, verbatim, from the
two leaves: `‖g'/g‖ ≤ 5 / (1/2) = 10 ≤ 11.7`. -/
theorem border_principal_logDeriv_le_near_one_of_leaves :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re → u.re ≤ 6 / 5 →
      ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 11.7 := by
  intro u hu h1 h2
  have him := border_im_of_near_one hu h1 h2
  have hg := norm_LFunctionTrivChar₁_one_ge_near_one u h1 h2 him
  have hd := norm_deriv_LFunctionTrivChar₁_one_le_near_one u h1 h2 him
  have hgpos : (0 : ℝ) < ‖DirichletCharacter.LFunctionTrivChar₁ 1 u‖ := by linarith
  rw [logDeriv_apply, norm_div, div_le_iff₀ hgpos]
  nlinarith

end LeanLab.HelfgottMajor.SplitPrincipalNearOneInlinedFile

namespace LeanLab.HelfgottMajor.SplitPrincipalBorderInlinedFile

open Real Finset
open LeanLab.HelfgottArcs Decomp269a Decomp269b
open LeanLab.HelfgottMajor.SplitStripCount LeanLab.HelfgottMajor.SplitVonMangoldtTsum

open Set MeasureTheory in
/-- `ζ(6/5) ≤ 6`, proved, from the integral comparison `ζ(σ) ≤ 1 + 1/(σ - 1)` at `σ = 6/5`, Mathlib
`AntitoneOn.abs_tsum_sub_sum_range_le_integral`; the true value is `5.5915...`. -/
theorem tsum_one_div_rpow_six_fifths_le :
    ∑' n : ℕ, 1 / (n : ℝ) ^ (6 / 5 : ℝ) ≤ 6 := by
  set f : ℝ → ℝ := fun x => 1 / x ^ (6 / 5 : ℝ) with hf
  have hEq : EqOn f (fun x : ℝ => x ^ (-(6 / 5) : ℝ)) (Ioi ((2 : ℕ) - 1 : ℝ)) := by
    intro x hx
    simp only [hf, rpow_neg (le_of_lt (lt_trans one_pos (by norm_num at hx ⊢; linarith))),
      one_div]
  have hpos : (0 : ℝ) < ((2 : ℕ) - 1 : ℝ) := by norm_num
  have hint : IntegrableOn f (Ioi ((2 : ℕ) - 1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(6/5)) (by norm_num) hpos).congr_fun ?_
      measurableSet_Ioi
    exact fun x hx => (hEq hx).symm
  have hanti : AntitoneOn f (Ici ((2 : ℕ) - 1 : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := by norm_num at hx; linarith
    have hx0 : 0 < x := by linarith
    simp only [hf]
    apply one_div_le_one_div_of_le (rpow_pos_of_pos hx0 _)
    exact rpow_le_rpow hx0.le hxy (by norm_num)
  have hnn : ∀ t ∈ Ioi ((2 : ℕ) - 1 : ℝ), 0 ≤ f t := by
    intro t ht
    have : (0:ℝ) < t := lt_trans hpos ht
    simp only [hf]; positivity
  have h := hanti.abs_tsum_sub_sum_range_le_integral (N := 2) (by norm_num) hint hnn
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEq,
    integral_Ioi_rpow_of_lt (by norm_num) hpos] at h
  have hs : ∑ n ∈ Finset.range 2, f n = 1 := by
    simp [hf, Finset.sum_range_succ]
  rw [hs] at h
  have h3 : -((2 : ℕ) - 1 : ℝ) ^ (-(6 / 5) + 1 : ℝ) / (-(6 / 5) + 1) = 5 := by norm_num
  rw [h3] at h
  have := (abs_le.mp h).2
  simp only [hf] at this
  linarith

/-- `-ζ'/ζ(σ) = ∑ Λ(n) n^{-σ} ≤ 1.03883 · 6` on `6/5 ≤ σ`, from the Rosser and Schoenfeld leaf
`psi_le_rosser_schoenfeld`, the proved Abel summation lemma and `ζ(6/5) ≤ 6`. -/
theorem vonMangoldt_tsum_le_of_six_fifths_le (σ : ℝ) (hσ : 6 / 5 ≤ σ) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ ≤ 1.03883 * 6 := by
  have hA : ∀ N : ℕ, ∑ n ∈ Ioc 0 N, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      1.03883 * (N : ℝ) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have h := psi_le_rosser_schoenfeld N (by exact_mod_cast hN)
      rwa [Chebyshev.psi, Nat.floor_natCast] at h
  have h1 := tsum_div_rpow_le_of_partial_sums_le _
    (fun n => ArithmeticFunction.vonMangoldt_nonneg) 1.03883 (6 / 5) (by norm_num) hA
  have h2 := tsum_one_div_rpow_six_fifths_le
  refine le_trans ?_ (h1.trans (by nlinarith))
  refine Summable.tsum_le_tsum (fun n => ?_) (vonMangoldt_real_summable (by linarith))
    (vonMangoldt_real_summable (by norm_num))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hσ

/-- For `1 < Re u`, the logarithmic derivative of `(s - 1) ζ(s)` splits as
`1/(u - 1) + L'/L(u)` with `L = L(s, 1 mod 1) = ζ`, proved from Mathlib's
`deriv_LFunctionTrivChar₁_apply_of_ne_one` and `LFunction_ne_zero_of_one_le_re`. -/
theorem logDeriv_LFunctionTrivChar₁_one_eq {u : ℂ} (hu : 1 < u.re) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u =
      1 / (u - 1) + logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) u := by
  have hu1 : u ≠ 1 := by rintro rfl; norm_num at hu
  have hsub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hu1) hu.le
  rw [logDeriv_apply, logDeriv_apply,
    DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hu1]
  have hv : DirichletCharacter.LFunctionTrivChar₁ 1 u =
      (u - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u :=
    Function.update_of_ne hu1 _ _
  rw [hv]
  field_simp
  ring

/-- The bound of the target on `6/5 ≤ Re u`: `‖1/(u - 1)‖ ≤ 5` and `‖ζ'/ζ(u)‖ ≤ 1.03883 · 6`.
Uses the Rosser and Schoenfeld leaf only. -/
theorem norm_logDeriv_LFunctionTrivChar₁_one_le {u : ℂ} (hu : 6 / 5 ≤ u.re) :
    ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 11.7 := by
  have hu1 : 1 < u.re := by linarith
  rw [logDeriv_LFunctionTrivChar₁_one_eq hu1]
  have hA := norm_logDeriv_LFunction_le_vonMangoldt_tsum (1 : DirichletCharacter ℂ 1) hu1
  have hB := vonMangoldt_tsum_le_of_six_fifths_le u.re hu
  have hC : ‖1 / (u - 1)‖ ≤ 5 := by
    have hre : (1 : ℝ) / 5 ≤ ‖u - 1‖ := by
      have := Complex.abs_re_le_norm (u - 1)
      rw [Complex.sub_re, Complex.one_re, abs_of_pos (by linarith)] at this
      linarith
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  calc _ ≤ ‖1 / (u - 1)‖ + _ := norm_add_le _ _
    _ ≤ 5 + 1.03883 * 6 := add_le_add hC (hA.trans hB)
    _ ≤ 11.7 := by norm_num

/-- LEAF: the short horizontal pieces `1 ≤ Re u ≤ 6/5`, `Im u = ±3/2`, of the border for
`g(s) = (s - 1) ζ(s)`, MEDIUM: a numerical fact about `ζ` at small height near `Re s = 1`, where
`ζ` has no zero; provable by an explicit Euler Maclaurin evaluation of `ζ` and `ζ'` on the two
segments.  mpmath gives a maximum of `0.5364` for `‖g'/g‖` there. -/
theorem border_principal_logDeriv_le_near_one :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re → u.re ≤ 6 / 5 →
      ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 11.7 :=
  LeanLab.HelfgottMajor.SplitPrincipalNearOneInlinedFile.border_principal_logDeriv_le_near_one_of_leaves

/-- The parent leaf `border_principal_logDeriv_le_of_one_le_re`, verbatim, from the leaf above
and the proved bound on `6/5 ≤ Re u`, which rests on the Rosser and Schoenfeld leaf. -/
theorem border_principal_logDeriv_le_of_one_le_re_split :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re → ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 11.7 := by
  intro u hu h1
  by_cases h2 : u.re ≤ 6 / 5
  · exact border_principal_logDeriv_le_near_one u hu h1 h2
  · exact norm_logDeriv_LFunctionTrivChar₁_one_le (not_le.mp h2).le

end LeanLab.HelfgottMajor.SplitPrincipalBorderInlinedFile

namespace LeanLab.HelfgottMajor.SplitStripCount

open Real MeasureTheory Set Filter
open scoped Topology LSeries.notation
open LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF: the trivial character on the part `1 ≤ Re u` of the border, where primitivity forces
`q = 1` and `g(s) = (s - 1) ζ(s)`, so `g'/g = 1/(s - 1) + ζ'/ζ(s)`; the bound `11.7` of the
parent with `log 1 = 0` is a numerical fact about `ζ` below height `3/2` near `Re s = 1`, where
`ζ` has no zero.  mpmath gives a maximum of `0.537` for `‖g'/g‖` on this part of the border.
MEDIUM. -/
theorem border_principal_logDeriv_le_of_one_le_re :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re → ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 11.7 :=
  LeanLab.HelfgottMajor.SplitPrincipalBorderInlinedFile.border_principal_logDeriv_le_of_one_le_re_split

/-- LEAF: the short horizontal pieces `1 ≤ Re u ≤ 11/10`, `Im u = ±3/2`, for a nontrivial
primitive character, the part of the parent border step where the prime sum is not absolutely
convergent.  It needs an explicit zero free region for `L(s, χ)` near `1 ± 3i/2` together with a
Landau or Borel Caratheodory bound for `L'/L`, Montgomery and Vaughan Theorem 11.4 in the
`O(log q)` form, here with the explicit coefficient `0.5`.  For prime moduli up to `211` the
maximum of `‖L'/L‖` on this part is about `2.03`, see the feed1122 note.  HARD: whether the
coefficient `0.5` is known unconditionally for all `q` is a QUESTION. -/
theorem border_nonprincipal_logDeriv_le_near_one (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re → u.re ≤ 11 / 10 →
      ‖logDeriv (DirichletCharacter.LFunction χ) u‖ ≤ 0.5 * log q + 11.7 := by
  sorry

/-! ### The assembly -/

/-- The parent leaf `border_logDeriv_le_of_one_le_re`, proved from the three leaves above and
the comparison `norm_logDeriv_LFunction_le_vonMangoldt_tsum`. -/
theorem border_logDeriv_le_of_one_le_re_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re →
      ‖logDeriv (fun s => if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
        else DirichletCharacter.LFunction χ s) u‖ ≤ 0.5 * log q + 11.7 := by
  intro u hu h1
  by_cases hχ1 : χ = 1
  · have hq : q = 1 := by
      have h := hχ
      rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at h
      exact h.symm
    subst hq
    simp only [hχ1, ite_true, Nat.cast_one, Real.log_one, mul_zero, zero_add]
    exact border_principal_logDeriv_le_of_one_le_re u hu h1
  · simp only [hχ1, ite_false]
    have hlogq : 0 ≤ log (q : ℝ) := Real.log_natCast_nonneg q
    by_cases h2 : 11 / 10 ≤ u.re
    · have a := norm_logDeriv_LFunction_le_vonMangoldt_tsum χ (by linarith : 1 < u.re)
      have b := vonMangoldt_tsum_le_of_eleven_tenths_le u.re h2
      have ha : (fun s => DirichletCharacter.LFunction χ s) = DirichletCharacter.LFunction χ :=
        rfl
      rw [ha]
      linarith
    · exact border_nonprincipal_logDeriv_le_near_one q χ hχ hχ1 u hu h1 (not_le.mp h2).le

end LeanLab.HelfgottMajor.SplitStripCount
