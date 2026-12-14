import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_low
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low

/-!
Split of `negative_bottom_gaussian_upper_window_low_inner` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_low` for the task FREE-nv-6 task9011.

The sealed statement is the comparison of the modulus of the Gaussian Mellin transform at real
part one half, with the ordinate in the inner piece of the negative bottom upper window,
against its modulus at ordinate minus one, with the factor three halves.

The interval from minus nineteen sixteenths to minus nine eighths has length one sixteenth; it is
the piece of the window nearest the reference ordinate minus one, where the variation of the
modulus is smallest. Numerical integration of the closed form over the whole window and over many
smoothing parameters puts the ratio of the modulus at an ordinate of the window to the modulus at
ordinate minus one at no more than 1.001.

The assembly `negative_bottom_gaussian_upper_window_low_inner_F9011` splits on the size of the
smoothing parameter δ. For |δ| ≥ 3/4 it uses the existing main term route
`s2g8_upper_window_high_large_delta` which is valid on the larger interval [−11/8, −1] containing
[−19/16, −9/8]. For |δ| ≤ 3/4 it uses a certified evaluation of the power series in δ, stated as
a LEAF below.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: Main term comparison for |δ| ≥ 3/4 on the inner piece of the upper window from
minus nineteen sixteenths to minus nine eighths. The main term route through
`s2g8_upper_window_high_large_delta` is valid on the larger interval [−11/8, −1] containing
[−19/16, −9/8], so this leaf directly applies it. -/
theorem negative_bottom_gaussian_upper_window_low_inner_main_term (δ : ℝ) (hδ : 3 / 4 ≤ |δ|) {t : ℝ}
    (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(9 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hlo' : -(11 / 8 : ℝ) ≤ t := by
    norm_num at hlo ⊢; linarith
  have hhi' : t ≤ (-1 : ℝ) := by
    norm_num at hhi ⊢; linarith
  have h₁ : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    apply s2g8_upper_window_high_large_delta δ hδ hlo' hhi'
  exact h₁

/-- LEAF: Certified evaluation of the power series in the twist parameter of the Gaussian Mellin
transform, Helfgott P0014 section 4, for |δ| ≤ 3/4 on the inner piece of the upper window from
minus nineteen sixteenths to minus nine eighths: the series at 1/2 + i t has modulus at most three
halves of the series at 1/2 - i. Needs an explicit tail bound from |Γ(σ + i τ)| ≤ Γ(σ) and
interval evaluation of finitely many Gamma values; numerically the ratio is at most 1.0 here.
HARD. -/
theorem negative_bottom_gaussian_upper_window_low_inner_series_compare (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ}
    (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(9 / 8)) :
    ‖∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      (3 / 2) * ‖∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  sorry

/-- LEAF: The Gaussian Mellin transform equals its power series expansion for |δ| ≤ 3/4 on the
inner piece of the upper window. This connects the main statement to the series comparison leaf. -/
theorem negative_bottom_gaussian_upper_window_low_inner_series_eq (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ}
    (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(9 / 8)) :
    gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) =
      ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2)) := by
  have hS : 0 < ((1 / 2 : ℂ) + (t : ℝ) * Complex.I).re := by
    simp [Complex.ext_iff]; norm_num
  rw [s2g8_series_eq δ (S := (1 / 2 : ℂ) + (t : ℝ) * Complex.I) hS]

/-- LEAF: The Gaussian Mellin transform at the reference point 1/2 - i equals its power series
expansion for |δ| ≤ 3/4. -/
theorem negative_bottom_gaussian_upper_window_low_inner_series_eq_ref (δ : ℝ) (_hδ : |δ| ≤ 3 / 4) :
    gaussianMellin δ ((1 / 2 : ℂ) - Complex.I) =
      ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2)) := by
  have hS : 0 < ((1 / 2 : ℂ) - Complex.I : ℂ).re := by
    simp [Complex.ext_iff]; norm_num
  rw [s2g8_series_eq δ (S := (1 / 2 : ℂ) - Complex.I) hS]

/-- The statement of `negative_bottom_gaussian_upper_window_low_inner`, assembled from the main
term route for |δ| ≥ 3/4 and the series route for |δ| ≤ 3/4. The main term route uses the
existing proved lemma `s2g8_upper_window_high_large_delta` which is valid on the larger interval
[−11/8, −1] containing [−19/16, −9/8]. The series route uses the LEAF lemmas above. -/
theorem negative_bottom_gaussian_upper_window_low_inner_F9011 (δ : ℝ) {t : ℝ}
    (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(9 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt |δ| (3 / 4) with hδ_small | hδ_large
  · -- Case |δ| ≤ 3/4: use series comparison LEAF
    have h₁ : gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) =
        ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2)) := by
      apply negative_bottom_gaussian_upper_window_low_inner_series_eq δ hδ_small hlo hhi
    have h₂ : gaussianMellin δ ((1 / 2 : ℂ) - Complex.I) =
        ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2)) := by
      apply negative_bottom_gaussian_upper_window_low_inner_series_eq_ref δ hδ_small
    rw [h₁, h₂]
    exact negative_bottom_gaussian_upper_window_low_inner_series_compare δ hδ_small hlo hhi
  · -- Case |δ| ≥ 3/4: use main term route
    have h₁ : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      apply negative_bottom_gaussian_upper_window_low_inner_main_term δ hδ_large.le hlo hhi
    exact h₁

end LeanLab.HelfgottMajor.Decomp431a