import LeanLab.Routes.GoldbachSub.TRow
import LeanLab.Routes.GoldbachSub.Master
import LeanLab.Routes.GoldbachSub.RangeG

/-!
# Goldbach numbers in intervals shorter than `log² x` under RH

AI-written Lean code (Claude), checked only by the Lean kernel.

Under the Riemann hypothesis and the cited inputs of the vendored development
`LeanLab.Vendor.GoldbachRH` (A. Vynohradov; the `𝒯` row of Proposition 13 by A. Bhojanapalli;
the first moment cover by He Li), for every real `x ≥ 4` and every `K` with `9/4 ≤ K ≤ 5/2` the
interval `(x, x + (log x - 2 log log x)² + K log x]` contains a Goldbach number.

The method is the vendored one with the relative interval length left free.

* `RHZeros`: the inputs about the zeros of `ζ`, bundled.
* `goldbach_c_all`: the theorem for `9/4 ≤ K ≤ 5/2`.
* `goldbach_c_nine_quarters`: the case `K = 9/4`.
* `HA_le_log_sq`: the length is at most `log² x` for `x ≥ 3.9e18`.
-/

open Real

namespace LeanLab.Routes.GoldbachShortC

open GoldbachRH GoldbachRH.Prop13 LeanLab.Routes.GoldbachSub

/-- The inputs about the zeros of `ζ`: the explicit formula for `ψ` (symmetric truncation, with
multiplicity), the two instances of the Weil explicit formula, the zero counting bound, and the
absence of zeros of height below 14. -/
structure RHZeros : Prop where
  /-- The explicit formula for `ψ`. -/
  ef : ExplicitFormulaPsi
  /-- Weil explicit formula, instance for `R(γ)`. -/
  weilR : WeilR
  /-- Weil explicit formula, instance for the averaged prime terms. -/
  weilEn : WeilEn
  /-- Explicit bound for `N(T)`. -/
  zeroCount : ZeroCount
  /-- No zeros with `0 < γ < 14`. -/
  noLow : NoLowZeros

/-- **Goldbach numbers in intervals shorter than `log² x`.** Assume RH, the bundled zero inputs,
Schoenfeld's bounds, Chandee's digamma bound, the three numerical inputs of the vendored paper and
the Goldbach verification to `4·10¹⁸`. For every real `x ≥ 4` and `9/4 ≤ K ≤ 5/2` there is a
Goldbach number in `(x, x + (log x - 2 log log x)² + K log x]`. -/
theorem goldbach_c_all (hRH : RiemannHypothesis)
    (hSchθ : RiemannHypothesis → SchoenfeldTheta) (hZeros : RHZeros)
    (hOHP : GoldbachVerifiedUpTo (4 * 10 ^ 18))
    (hCh : Chandee) (hMom : SincLogMoments) (h4 : L4) (h2 : L2) (hSch : SchoenfeldPsi)
    {K : ℝ} (hK1 : 9 / 4 ≤ K) (hK2 : K ≤ 5 / 2) :
    ∀ x : ℝ, 4 ≤ x →
      ∃ n : ℕ, IsGoldbachNumber n ∧ x < n ∧
        (n : ℝ) ≤ x + ((log x - 2 * log (log x)) ^ 2 + K * log x) := by
  intro x hx
  by_cases hsmall : x < 3.9e18
  · refine small_range_gen hOHP hx hsmall ?_
    have hlog4 : (1 : ℝ) ≤ log x := by
      rw [le_log_iff_exp_le (by linarith)]
      exact (exp_one_lt_d9.le.trans (by norm_num)).trans hx
    nlinarith [sq_nonneg (log x - 2 * log (log x))]
  push Not at hsmall
  have hx0 : 0 < x := by linarith
  have hL : (42.8 : ℝ) ≤ log x := by
    rw [le_log_iff_exp_le hx0]; exact exp_42_8_le.trans hsmall
  have hT : TRowG :=
    tRowG_of_cited hZeros.weilR hCh hZeros.weilEn hZeros.zeroCount hZeros.noLow hMom h4 h2 hSch
  have hxe : x = exp (log x) := (exp_log hx0).symm
  have hdiv : HA K (log x) / x = HA K (log x) * exp (-log x) := by
    rw [exp_neg, exp_log hx0, div_eq_mul_inv]
  have hsqrt : √x = exp (log x / 2) := by
    rw [exp_half, exp_log hx0]
  have hR := range_A hK1 hK2 hL
  have := masterG hRH hSchθ hZeros.ef hT (H := HA K (log x)) hsmall (HA_ge_two hK1 hK2 hL)
    (HA_le_sq hK1 hK2 hL) (by rw [hdiv, hsqrt]; exact hR)
  simpa [HA] using this

/-- The case `K = 9/4`: a Goldbach number in `(x, x + (log x - 2 log log x)² + (9/4) log x]`. -/
theorem goldbach_c_nine_quarters (hRH : RiemannHypothesis)
    (hSchθ : RiemannHypothesis → SchoenfeldTheta) (hZeros : RHZeros)
    (hOHP : GoldbachVerifiedUpTo (4 * 10 ^ 18))
    (hCh : Chandee) (hMom : SincLogMoments) (h4 : L4) (h2 : L2) (hSch : SchoenfeldPsi) :
    ∀ x : ℝ, 4 ≤ x →
      ∃ n : ℕ, IsGoldbachNumber n ∧ x < n ∧
        (n : ℝ) ≤ x + ((log x - 2 * log (log x)) ^ 2 + 9 / 4 * log x) :=
  goldbach_c_all hRH hSchθ hZeros hOHP hCh hMom h4 h2 hSch le_rfl (by norm_num)

/-- The length is at most `log² x` once `log x ≥ 42.8`. -/
theorem HA_le_log_sq {K x : ℝ} (hK1 : 9 / 4 ≤ K) (hK2 : K ≤ 5 / 2) (hL : 42.8 ≤ log x) :
    (log x - 2 * log (log x)) ^ 2 + K * log x ≤ log x ^ 2 :=
  HA_le_sq hK1 hK2 hL

end LeanLab.Routes.GoldbachShortC
