import LeanLab.BhowmikGrimmelt2026.Prep1121BGFinish
import LeanLab.LPZ2007.PrimeExplicitWindow839
import LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Pintz 2018 pages 14 and 23 and Davenport second edition pages 117 and 118.
The existing endpoint comparison takes Davenport's full integer formula.
The port gives the half-weight formula and the adapter fills in the endpoint.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- Subtract Davenport's endpoint formulas for a primitive nonprincipal character.
The same zero inventory is used at both endpoints. The low reciprocal correction
cancels and the power-of-a-prime terms are included in the error. -/
theorem pintz_nonprincipal_prime_window851 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      4 ≤ X → q ≤ X → χ.IsPrimitive → χ ≠ 1 → ∀ (a b : ℕ),
      2 ≤ a → a ≤ b → b ≤ X → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ √(X : ℝ)) →
      ‖(∑ m ∈ Ioc a b, if m.Prime then (Λ m : ℂ) * χ (m : ZMod q) else 0) +
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < √(X : ℝ)),
          ((analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
        C * √(X : ℝ) * log X ^ 2 :=
  eq25_nonprincipal_prime_explicit_window839
    (LeanLab.BhowmikGrimmelt2026.davenport_integer_formula_of592
      LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.davenport_half_formula_assembled)


/-- For a zero below the half line, subtracting the endpoints gives a
uniform square-root bound, with one inverse power of height above one.
This bounds the terms removed in passing to Pintz display 4.16. -/
theorem pintz_left_zero_window851 {a b : ℝ} {ρ : ℂ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re ≤ 1 / 2) :
    ‖((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ 2 * √b / max 1 |ρ.im| := by
  have ha₀ : 0 < a := by linarith
  have hb : 1 ≤ b := ha.trans hab
  by_cases hheight : |ρ.im| ≤ 1
  · rw [max_eq_left hheight, div_one]
    have hzero : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact fun h => (not_le.mpr ha₀) h.1
    have hpower : ρ - 1 ≠ -1 := by
      intro he
      have hre := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re] at hre
      linarith
    have hintegral : (∫ x : ℝ in a..b, (x : ℂ) ^ (ρ - 1)) =
        ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ := by
      rw [integral_cpow (Or.inr ⟨hpower, hzero⟩), sub_add_cancel]
    rw [← hintegral]
    calc
      _ ≤ ∫ x in a..b, ‖(x : ℂ) ^ (ρ - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, x ^ (ρ.re - 1) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        dsimp only
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha₀.trans_le hx.1)]
        simp only [Complex.sub_re, Complex.one_re]
      _ ≤ ∫ x in a..b, x ^ (-(1 / 2 : ℝ)) := by
        apply intervalIntegral.integral_mono_on hab
          (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero))
          (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero))
        intro x hx
        exact Real.rpow_le_rpow_of_exponent_le (ha.trans hx.1) (by linarith)
      _ = 2 * (√b - √a) := by
        rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]
        ring
      _ ≤ _ := by linarith [Real.sqrt_nonneg a]
  · have ht : 1 < |ρ.im| := lt_of_not_ge hheight
    rw [max_eq_right ht.le, norm_div]
    have hsize (x : ℝ) (hx : 1 ≤ x) : ‖(x : ℂ) ^ ρ‖ ≤ √x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx hρ₁
    have hdiff : ‖(b : ℂ) ^ ρ - (a : ℂ) ^ ρ‖ ≤ 2 * √b :=
      (norm_sub_le _ _).trans (by linarith [hsize b hb, hsize a ha, Real.sqrt_le_sqrt hab])
    exact (div_le_div_of_nonneg_right hdiff (norm_nonneg ρ)).trans
      (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans ht) (Complex.abs_im_le_norm ρ))

end LeanLab.LPZ2007
