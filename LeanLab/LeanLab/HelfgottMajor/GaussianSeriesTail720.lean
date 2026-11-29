import LeanLab.HelfgottMajor.GaussianTail720
import LeanLab.HelfgottMajor.Decomp454e

/-!
Complex coefficient series tail supplies for the two small twist window leaves.
An independent termwise Gamma comparison combines with the certified real majorant tails.
Source profile is P0014 page 43, proof of display 4.43. These are derived support estimates.
The statements concern the displayed coefficient series.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussianMajorant720
open Real

/-- A complex coefficient term is bounded by the real Gaussian Gamma majorant whenever
its coefficient norm is at most c. Derived support for the Gaussian series, P0014 page 43.
-/
theorem complex_coefficient_term_le (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c)
    (s : ℂ) (hs : s.re = 1 / 2) (n : ℕ) :
    ‖z ^ n / (n.factorial : ℂ) *
      ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))‖ ≤
    c ^ n / (n.factorial : ℝ) *
      ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4)) := by
  have hc : 0 ≤ c := (norm_nonneg z).trans hz
  have hre1 : ((s + n) / 2 - 1).re = (n : ℝ) / 2 - 3 / 4 := by simp [hs]; ring
  have hre2 : ((s + n) / 2).re = (n : ℝ) / 2 + 1 / 4 := by simp [hs]; ring
  have hG := Decomp454e.norm_Gamma_le_real ((s + n) / 2)
    (by rw [hre2]; positivity)
  rw [hre2] at hG
  have h2 : ‖(2 : ℂ) ^ ((s + n) / 2 - 1)‖ = (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) ((s + n) / 2 - 1)
    rw [hre1] at h
    simpa using h
  rw [norm_mul, norm_mul _ (Complex.Gamma _), h2, norm_div, norm_pow, Complex.norm_natCast]
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h20 : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) := by positivity
  apply mul_le_mul _ (mul_le_mul_of_nonneg_left hG h20) (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n) hf.le

/-- Exact supply for the upper window seventy term complex coefficient tail.
The twist has absolute value at most three quarters and the real part is one half.
Derived Gaussian support for P0014 page 43.
-/
theorem upper_window_complex_tail (δ : ℝ) (hδ : |δ| ≤ 3 / 4)
    (s : ℂ) (hs : s.re = 1 / 2) :
    ‖(∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))) -
        ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))‖ ≤ 1 / 1000 := by
  have hz : ‖2 * (π : ℂ) * (δ : ℂ) * Complex.I‖ ≤ 3 * π / 2 := by
    have he : ‖2 * (π : ℂ) * (δ : ℂ) * Complex.I‖ = 2 * π * |δ| := by
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [he]
    calc 2 * π * |δ| ≤ 2 * π * (3 / 4) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = _ := by ring
  have hb := complex_coefficient_term_le _ (3 * π / 2) hz s hs
  have hm := gaussian_majorant_summable (3 * π / 2) (by positivity)
  have hf : Summable (fun n : ℕ => (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
      ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))) :=
    Summable.of_norm_bounded hm hb
  rw [← hf.sum_add_tsum_nat_add 70, add_sub_cancel_left]
  have hm70 := (summable_nat_add_iff 70).mpr hm
  refine (tsum_of_norm_bounded hm70.hasSum (fun i => ?_)).trans gaussian_majorant_numeric_tails.1
  have h := hb (i + 70)
  push_cast at h ⊢
  exact h

/-- Exact supply for the lower window complex coefficient tail with forty terms removed.
The twist has absolute value at most one half and the real part is one half.
Summability and the one ten thousandth tail bound are both supplied.
Derived Gaussian support for P0014 page 43.
-/
theorem lower_window_complex_tail (δ : ℝ) (hδ : |δ| ≤ 1 / 2)
    {S : ℂ} (hS : S.re = 1 / 2) :
    Summable (fun n : ℕ => (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((S + n) / 2 - 1) * Complex.Gamma ((S + n) / 2))) ∧
      ‖∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ (n + 40) / ((n + 40).factorial : ℂ) *
          ((2 : ℂ) ^ ((S + ((n + 40 : ℕ) : ℂ)) / 2 - 1) *
            Complex.Gamma ((S + ((n + 40 : ℕ) : ℂ)) / 2))‖ ≤ 1 / 10000 := by
  have hsum := gaussian_majorant_summable π Real.pi_pos.le
  have htail := gaussian_majorant_numeric_tails.2
  have hz : ‖2 * (π : ℂ) * (δ : ℂ) * Complex.I‖ ≤ π := by
    have he : ‖2 * (π : ℂ) * (δ : ℂ) * Complex.I‖ = 2 * π * |δ| := by
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [he]
    calc 2 * π * |δ| ≤ 2 * π * (1 / 2) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = _ := by ring
  have hterm := complex_coefficient_term_le _ π hz S hS
  refine ⟨Summable.of_norm_bounded hsum hterm, ?_⟩
  have hs40 := (summable_nat_add_iff 40).mpr hsum
  exact (tsum_of_norm_bounded hs40.hasSum (fun n => hterm (n + 40))).trans htail

end LeanLab.HelfgottMajor.GaussianMajorant720
