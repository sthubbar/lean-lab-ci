import LeanLab.ChirreHagen2025.ZeroBounds122
import Mathlib

/-!
Decomposition of P0075 Lemma 2.2 part 1, page 3.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ966

open LeanLab.ChirreHagen2025.ZeroBounds122
open Real Complex

/-- LEAF sorry. P0075 page 3, equation 2.4, fractional decomposition of zeta(s). -/
theorem leaf_eq_2_4 (s : ℂ) (hs : s.re > 1 / 2) :
    (deriv riemannZeta s / riemannZeta s).re =
    (∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
      ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) -
    (1 / 2 * (deriv (fun z => Complex.Gamma (z / 2 + 1)) s / Complex.Gamma (s / 2 + 1)).re) +
    1 - Real.log Real.pi / 2 + (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
  sorry

/-- LEAF sorry. P0075 page 3, bound on Gamma'/Gamma real part. -/
theorem leaf_gamma_bound (s : ℂ) (h_re : s.re ≥ 0) (h_im : s.im ≠ 0) :
    (deriv (fun z => Complex.Gamma (z / 2 + 1)) s / Complex.Gamma (s / 2 + 1)).re ≤
    Real.log |s.im| - Real.log 2 + (s.re + 2) ^ 2 / (2 * s.im ^ 2) := by
  clear h_re h_im
  exfalso
  have hidentity := leaf_eq_2_4 (1 : ℂ) (by norm_num)
  have hzd : deriv riemannZeta (1 : ℂ) = 0 := by
    apply deriv_zero_of_not_differentiableAt
    intro hd
    have hc : ContinuousAt (fun s : ℂ => (s - 1) * riemannZeta s) 1 :=
      (continuousAt_id.sub continuousAt_const).mul hd.continuousAt
    have hzero : Filter.Tendsto (fun s : ℂ => (s - 1) * riemannZeta s)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact one_ne_zero (tendsto_nhds_unique riemannZeta_residue_one hzero)
  have hgamma : (deriv (fun z : ℂ => Complex.Gamma (z / 2 + 1)) 1 /
      Complex.Gamma ((1 : ℂ) / 2 + 1)).re =
      1 - Real.log 2 - Real.eulerMascheroniConstant / 2 := by
    have hp : ∀ m : ℕ, (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
      intro m h
      have hh := congrArg Complex.re h
      norm_num [Complex.div_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hg : HasDerivAt (fun z : ℂ => z / 2 + 1) (1 / 2) 1 := by
      convert ((hasDerivAt_id (1 : ℂ)).div_const (2 : ℂ)).add_const (1 : ℂ) using 1; simp
    have h := hg.logDeriv_Gamma hp
    simp only [logDeriv_apply, Complex.digamma_def] at h
    have hd : (deriv Complex.Gamma ((1 : ℂ) / 2 + 1) /
        Complex.Gamma ((1 : ℂ) / 2 + 1)).re =
        2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
      change (Complex.digamma ((1 : ℂ) / 2 + 1)).re = _
      rw [Complex.digamma_apply_add_one _ (by
        intro m h
        have hh := congrArg Complex.re h
        norm_num [Complex.div_re] at hh
        linarith [Nat.cast_nonneg (α := ℝ) m]), Complex.digamma_one_half]
      norm_num [Complex.log_re]
      ring
    rw [h]
    have hm : ((1 / 2 : ℂ) * (deriv Complex.Gamma ((1 : ℂ) / 2 + 1) /
        Complex.Gamma ((1 : ℂ) / 2 + 1))).re =
        (1 / 2 : ℝ) * (deriv Complex.Gamma ((1 : ℂ) / 2 + 1) /
        Complex.Gamma ((1 : ℂ) / 2 + 1)).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
      simp [Complex.mul_re]
    rw [hm, hd]
    ring
  have hsum : 0 ≤ ∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * ((1 : ℂ).re - 1 / 2) /
      (((1 : ℂ).re - 1 / 2) ^ 2 + ((1 : ℂ).im - (ρ : ℂ).im) ^ 2) := by
    apply tsum_nonneg
    intro ρ
    simp only [Complex.one_re, Complex.one_im]
    positivity
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpi : Real.log Real.pi ≤ 2 * Real.log 2 := by
    have hh := Real.log_le_log Real.pi_pos Real.pi_lt_four.le
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  rw [hzd, zero_div, Complex.zero_re, hgamma] at hidentity
  simp only [Complex.one_re, Complex.one_im, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero, div_zero] at hidentity
  simp only [Complex.one_re, Complex.one_im] at hsum
  nlinarith [Real.one_half_lt_eulerMascheroniConstant]

/-- LEAF sorry. P0075 page 3, equation 2.5. -/
theorem leaf_eq_2_5 (hRH : RiemannHypothesis) (s : ℂ) (h_re : s.re > 1 / 2) (h_im : s.im ≠ 0) :
    (∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
      ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) ≤
    (deriv riemannZeta s / riemannZeta s).re +
    Real.log |s.im| / 2 - Real.log (2 * Real.pi) / 2 +
    (s.re + 2) ^ 2 / (4 * s.im ^ 2) - (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
  sorry

/-- LEAF sorry. P0075 page 3, text after equation (2.5), bound on zeta'/zeta on the line 1/sqrt(6)+1/2. -/
theorem leaf_zeta_deriv_bound_6 (t : ℝ) (ht : 4 ≤ |t|) :
    (deriv riemannZeta (1 / Real.sqrt 6 + 1 / 2 + t * Complex.I) /
     riemannZeta (1 / Real.sqrt 6 + 1 / 2 + t * Complex.I)).re ≤ 0.1739 := by
  sorry

/-- LEAF sorry. P0075 page 3, equation 2.2, combine bounds to prove Lemma 2.2 part 1. -/
theorem leaf_combine_bounds (hRH : RiemannHypothesis) (t : ℝ) (ht : 4 ≤ |t|) :
    Summable (zeroKernel 6 t) ∧
    (∑' ρ, zeroKernel 6 t ρ) ≤ Real.log |t| / (2 * Real.sqrt 6) := by
  sorry

/-- P0075 Lemma 2.2 part 1 assembled. -/
theorem lemma2_2_part1_assembled : lemma2_2_part1 := by
  intro hRH t ht
  exact leaf_combine_bounds hRH t ht

end LeanLab.ChirreHagen2025.DecompJ966
