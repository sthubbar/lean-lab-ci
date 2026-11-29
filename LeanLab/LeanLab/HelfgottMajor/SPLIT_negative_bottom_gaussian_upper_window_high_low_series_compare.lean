import LeanLab.HelfgottMajor.GaussianSeriesTail721
import LeanLab.HelfgottMajor.Decomp454e
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low

/-!
Split of `negative_bottom_gaussian_upper_window_high_low_series_compare` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low`, burst-20261124,
agent S2G8, KEEP GOING after unit S2-27.

Route: truncate the power series in the twist parameter of the Gaussian Mellin transform,
Helfgott P0014 section 4, after seventy terms. The tail is bounded termwise by
`|Γ(σ + i τ)| ≤ Γ(σ)` and `|2^(s/2)| = 2^(Re s / 2)`, which for `|δ| ≤ 3/4` and real part one half
gives at most `Σ_(n ≥ 70) (3 π / 2)^n / n! 2^(n/2 - 3/4) Γ(n/2 + 1/4)`, about 0.000364. The
remaining comparison is of two explicit polynomials of degree 69 in `δ`.

Numerical record, S2G8, mpmath at 30 digits: the tail majorant is 0.000364 at 70 terms; over `δ`
in a grid of step 0.025 on `[-3/4, 3/4]` and ordinates of step 1/256 on `[-17/16, -67/64]`, the
quotient `(‖S_70(t)‖ + 1/1000) / (‖S_70(-1)‖ - 1/1000)` is at most 1.042, against three halves; the
smallest value of `‖S_70(-1)‖` on that grid is about 0.0494, at `|δ| = 3/4`.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- PROVED. Termwise majorant for the power series in the twist parameter of the Gaussian Mellin
transform, Helfgott P0014 section 4: for `|δ| ≤ 3/4` and real part one half, the `n`th term has
modulus at most `(3 π / 2)^n / n! 2^(n/2 - 3/4) Γ(n/2 + 1/4)`, from `|Γ(σ + i τ)| ≤ Γ(σ)`, which is
`Decomp454e.norm_Gamma_le_real`, and `|2^z| = 2^(Re z)`. -/
theorem s2g8_series_term_norm_le (δ : ℝ) (hδ : |δ| ≤ 3 / 4) (s : ℂ) (hs : s.re = 1 / 2) (n : ℕ) :
    ‖(2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))‖ ≤
      (3 * π / 2) ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4)) := by
  have hre1 : ((s + n) / 2 - 1).re = (n : ℝ) / 2 - 3 / 4 := by
    simp [hs]; ring
  have hre2 : ((s + n) / 2).re = (n : ℝ) / 2 + 1 / 4 := by
    simp [hs]; ring
  have hpos : 0 < ((s + n) / 2).re := by rw [hre2]; positivity
  have hG := LeanLab.HelfgottMajor.Decomp454e.norm_Gamma_le_real _ hpos
  rw [hre2] at hG
  have h2 : ‖(2 : ℂ) ^ ((s + n) / 2 - 1)‖ = (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) ((s + n) / 2 - 1)
    rw [hre1] at this
    simpa using this
  have hb : ‖2 * (π : ℂ) * (δ : ℂ) * Complex.I‖ ≤ 3 * π / 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [norm_mul, norm_mul _ (Complex.Gamma _), h2, norm_div, norm_pow, Complex.norm_natCast]
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h20 : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) := by positivity
  apply mul_le_mul _ (mul_le_mul_of_nonneg_left hG h20) (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb n) hf.le

/-- LEAF: tail bound for the power series in the twist parameter of the Gaussian Mellin transform,
Helfgott P0014 section 4: for `|δ| ≤ 3/4` and real part one half, the series minus its first
seventy terms has modulus at most one thousandth. From `|Γ(σ + i τ)| ≤ Γ(σ)`, the bound is the real
tail `Σ_(n ≥ 70) (3 π / 2)^n / n! 2^(n/2 - 3/4) Γ(n/2 + 1/4)`, numerically 0.000364. MEDIUM. -/
theorem negative_bottom_gaussian_upper_window_high_low_series_tail (δ : ℝ) (hδ : |δ| ≤ 3 / 4)
    (s : ℂ) (hs : s.re = 1 / 2) :
    ‖(∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))) -
        ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))‖ ≤ 1 / 1000 := by
  have hmajorant :
    ∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
        ((2 : ℝ) ^ (((n + 70 : ℕ) : ℝ) / 2 - 3 / 4) * Real.Gamma (((n + 70 : ℕ) : ℝ) / 2 + 1 / 4)) ≤
      1 / 1000 := by
    have h := GaussianSeriesTail721.gaussian_series_majorant_tail_seventy.2
    convert h using 1 <;> congr 1 <;> funext n <;> congr 2 <;> ring

  have hb := s2g8_series_term_norm_le δ hδ s hs
  have hm :
    Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) := by
    have h := GaussianSeriesTail721.gaussian_series_majorant_summable (3 * π / 2) (by positivity)
    convert h using 1 <;> congr 1 <;> funext n <;> congr 2 <;> ring
  have hf : Summable (fun n : ℕ => (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))) :=
    Summable.of_norm_bounded hm hb
  rw [← hf.sum_add_tsum_nat_add 70, add_sub_cancel_left]
  have hm70 := (summable_nat_add_iff 70).mpr hm
  refine (tsum_of_norm_bounded hm70.hasSum (fun i => ?_)).trans hmajorant
  have := hb (i + 70)
  push_cast at this ⊢
  exact this


/-- LEAF: certified comparison of the seventy term truncations of the power series in the twist
parameter of the Gaussian Mellin transform, Helfgott P0014 section 4, for `|δ| ≤ 3/4` and ordinates
from minus seventeen sixteenths to minus sixty seven sixty fourths, with the tail allowance one
thousandth on each side. Numerically the quotient is at most 1.042 against three halves. HARD. -/
theorem negative_bottom_gaussian_upper_window_high_low_series_finite (δ : ℝ) (hδ : |δ| ≤ 3 / 4)
    {t : ℝ} (hlo : -(17 / 16) ≤ t) (hhi : t ≤ -(67 / 64)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ + 1 / 1000 ≤
      (3 / 2) * (‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ - 1 / 1000) := by
  sorry

/-- Assembly of `negative_bottom_gaussian_upper_window_high_low_series_compare`, exactly its
statement, from the tail LEAF at both points and the finite comparison LEAF, by the triangle
inequality. -/
theorem negative_bottom_gaussian_upper_window_high_low_series_compare_split (δ : ℝ)
    (hδ : |δ| ≤ 3 / 4) {t : ℝ} (hlo : -(17 / 16) ≤ t) (hhi : t ≤ -(67 / 64)) :
    ‖∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      (3 / 2) * ‖∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  have h1 := negative_bottom_gaussian_upper_window_high_low_series_tail δ hδ
    ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) (by simp)
  have h2 := negative_bottom_gaussian_upper_window_high_low_series_tail δ hδ
    ((1 / 2 : ℂ) - Complex.I) (by simp)
  have h3 := negative_bottom_gaussian_upper_window_high_low_series_finite δ hδ hlo hhi
  set A := ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))
  set B := ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))
  set SA := ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))
  set SB := ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))
  have tA : ‖A‖ ≤ ‖A - SA‖ + ‖SA‖ := norm_le_norm_sub_add _ _
  have tB : ‖SB‖ ≤ ‖SB - B‖ + ‖B‖ := norm_le_norm_sub_add _ _
  rw [norm_sub_rev] at tB
  linarith

end LeanLab.HelfgottMajor.Decomp431a
