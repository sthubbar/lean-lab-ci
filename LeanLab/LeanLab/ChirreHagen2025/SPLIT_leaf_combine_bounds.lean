import LeanLab.ChirreHagen2025.DecompJ966

/-!
Split of `DecompJ966.leaf_combine_bounds` into its combination steps.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ966

open LeanLab.ChirreHagen2025.ZeroBounds122
open Real Complex

/-- LEAF: the scaling identity that turns a fractional decomposition summand with weight m at real part one half plus the square root of six and height y into the square root of six times the matching zero kernel term. -/
theorem leaf_zero_kernel_term (t m y : ℝ) :
    m * ((1 / 2 + Real.sqrt 6) - 1 / 2) /
      (((1 / 2 + Real.sqrt 6) - 1 / 2) ^ 2 + (t - y) ^ 2) =
    Real.sqrt 6 * (m / (6 + (t - y) ^ 2)) := by
  sorry

/-- LEAF: summability of the zero kernel at 6 for every real height t under the Riemann hypothesis. -/
theorem leaf_zero_kernel_summable (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (zeroKernel 6 t) := by
  sorry

/-- LEAF: the real part of the logarithmic derivative of zeta on the vertical line with real part one half plus the square root of six is at most 0.1739. -/
theorem leaf_zeta_deriv_bound_sqrt6 (t : ℝ) :
    (deriv riemannZeta (((1 / 2 + Real.sqrt 6 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
      riemannZeta (((1 / 2 + Real.sqrt 6 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ 0.1739 := by
  sorry

/-- LEAF: the elementary remainder terms together with the constant 0.1739 stay below half the logarithm of two pi for every height of absolute value at least 4. -/
theorem leaf_remainder_constant (t : ℝ) (ht : 4 ≤ |t|) :
    0.1739 - Real.log (2 * Real.pi) / 2 +
      ((1 / 2 + Real.sqrt 6) + 2) ^ 2 / (4 * t ^ 2) -
      ((1 / 2 + Real.sqrt 6) - 1) /
        (((1 / 2 + Real.sqrt 6) - 1) ^ 2 + t ^ 2) ≤ 0 := by
  sorry

theorem leaf_combine_bounds_split (hRH : RiemannHypothesis) (t : ℝ) (ht : 4 ≤ |t|) :
    Summable (zeroKernel 6 t) ∧ (∑' ρ, zeroKernel 6 t ρ) ≤ Real.log |t| / (2 * Real.sqrt 6) := by
  have hsum : Summable (zeroKernel 6 t) := leaf_zero_kernel_summable hRH t
  refine ⟨hsum, ?_⟩
  have hsqrt6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht
    norm_num at ht
  let s : ℂ := ((1 / 2 + Real.sqrt 6 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hre : s.re = 1 / 2 + Real.sqrt 6 := by simp [s]
  have him : s.im = t := by simp [s]
  have hre_gt : s.re > 1 / 2 := by rw [hre]; linarith
  have him_ne : s.im ≠ 0 := by rw [him]; exact ht_ne
  have h25 := leaf_eq_2_5 hRH s hre_gt him_ne
  have hterm : ∀ ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
        ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2) =
      Real.sqrt 6 * zeroKernel 6 t ρ := by
    intro ρ
    rw [hre, him]
    have h := leaf_zero_kernel_term t (analyticOrderNatAt riemannZeta ρ : ℝ) (ρ : ℂ).im
    simpa [zeroKernel] using h
  have hleft : (∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
        ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) =
      Real.sqrt 6 * ∑' ρ, zeroKernel 6 t ρ := by
    rw [tsum_congr hterm]
    exact tsum_mul_left
  have hR1 : (∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
        ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) ≤
      0.1739 + Real.log |t| / 2 - Real.log (2 * Real.pi) / 2 +
        ((1 / 2 + Real.sqrt 6) + 2) ^ 2 / (4 * t ^ 2) -
        ((1 / 2 + Real.sqrt 6) - 1) / (((1 / 2 + Real.sqrt 6) - 1) ^ 2 + t ^ 2) := by
    refine le_trans h25 ?_
    have hb : (deriv riemannZeta (((1 / 2 + Real.sqrt 6 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta (((1 / 2 + Real.sqrt 6 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ 0.1739 :=
      leaf_zeta_deriv_bound_sqrt6 t
    have hb' : (deriv riemannZeta s / riemannZeta s).re ≤ 0.1739 := hb
    rw [hre, him]
    linarith [hb']
  have hbound : (∑' ρ, zeroKernel 6 t ρ) * Real.sqrt 6 ≤ Real.log |t| / 2 := by
    have hrem := leaf_remainder_constant t ht
    rw [hleft] at hR1
    linarith [hR1, hrem]
  have h2 : (∑' ρ, zeroKernel 6 t ρ) * (2 * Real.sqrt 6) =
      2 * ((∑' ρ, zeroKernel 6 t ρ) * Real.sqrt 6) := by ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 6), h2]
  linarith [hbound]

end LeanLab.ChirreHagen2025.DecompJ966
