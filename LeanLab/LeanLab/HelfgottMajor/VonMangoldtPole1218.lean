import LeanLab.HelfgottMajor.PrincipalNearOneReal1218

/-! The text of `VonMangoldt715` under a namespace of its own, so that `SPLIT_vonMangoldt_tsum_eleven_tenths_le`
can use the pole bound without declaring again the helpers of the files that import it.  AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.VonMangoldtPole1218
open Real MeasureTheory Set Filter
open scoped Topology LSeries.notation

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

end LeanLab.HelfgottMajor.VonMangoldtPole1218

namespace LeanLab.HelfgottMajor.VonMangoldtPole1218
open Complex
open scoped LSeries.notation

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

/-- The real von Mangoldt series is at most the polar term plus one from one to six fifths.
Davenport chapter 12 and the Euler Maclaurin estimate of Titchmarsh section 2.1. -/
theorem vonMangoldt_real_pole_bound {x : ℝ} (h1 : 1 < x) (h2 : x ≤ 6/5) :
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ)^x ≤ 1/(x-1)+1 := by
  have hreg := PrincipalNearOneReal1218.regular_logDeriv_real h1 h2
  have hx : 1 < (x:ℂ).re := h1
  have ht : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n:ℝ)^x : ℝ):ℂ) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x:ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl|hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hx, neg_div,
    ← logDeriv_apply] at ht
  have hs := logDeriv_LFunctionTrivChar₁_one_eq hx
  rw [DirichletCharacter.LFunction_modOne_eq] at hs
  have he : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n:ℝ)^x : ℝ):ℂ) =
      1/((x:ℂ)-1) - logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) x := by
    rw [ht, hs]; ring
  have hreal := congrArg Complex.re he
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_re] at hreal
  linarith [(abs_le.mp (Complex.abs_re_le_norm (logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) (x:ℂ)))).1]

end LeanLab.HelfgottMajor.VonMangoldtPole1218
