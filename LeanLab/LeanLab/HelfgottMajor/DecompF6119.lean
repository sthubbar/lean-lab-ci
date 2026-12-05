import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_low
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_upper_window_high_low_series_compare
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_main_term_compare

/-!
# Split of the far piece of the negative bottom upper window

This file decomposes the comparison on the ordinate interval from minus five quarters to minus
thirtynine thirtyseconds.  The small parameter route expands the Gaussian Mellin transform in the
twist parameter and truncates the expansion after seventy terms.  The large parameter route
compares the transform with its endpoint main term.  The two routes meet at absolute twist
three quarters.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF Small parameter expansion step.  For an absolute twist at most three quarters, the
Gaussian Mellin transform at a point in the positive half plane is the everywhere convergent
power series whose coefficient of degree n is the untwisted Gaussian Mellin transform at the
point plus n. -/
theorem negative_bottom_gaussian_upper_window_low_outer_F6119_series_expansion
    (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {s : ℂ} (hs : 0 < s.re) :
    gaussianMellin δ s =
      ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2)) := by
  sorry

/-- LEAF Small parameter tail step.  For an absolute twist at most three quarters, the part of
the power series after its first seventy terms has norm at most one thousandth at a point with
real part one half. -/
theorem negative_bottom_gaussian_upper_window_low_outer_F6119_series_tail
    (δ : ℝ) (hδ : |δ| ≤ 3 / 4) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖(∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2)) -
        ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))‖ ≤
      1 / 1000 := by
  have hmajorant :
      ∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
          ((2 : ℝ) ^ (((n + 70 : ℕ) : ℝ) / 2 - 1) *
            Real.Gamma (((n + 70 : ℕ) : ℝ) / 2 + 1 / 4)) ≤ 1 / 1000 := by
    have h := GaussianSeriesTail721.gaussian_series_majorant_tail_seventy.2
    convert h using 1 <;> congr 1 <;> funext n <;> congr 2 <;> ring
  have hb := s2g8_series_term_norm_le δ hδ s hs
  have hm :
      Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) := by
    have h := GaussianSeriesTail721.gaussian_series_majorant_summable (3 * π / 2) (by positivity)
    convert h using 1 <;> congr 1 <;> funext n <;> congr 2 <;> ring
  have hf : Summable (fun n : ℕ => (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
      (n.factorial : ℂ) * ((2 : ℂ) ^ ((s + n) / 2 - 1) * Complex.Gamma ((s + n) / 2))) :=
    Summable.of_norm_bounded hm hb
  rw [← hf.sum_add_tsum_nat_add 70, add_sub_cancel_left]
  have hm70 := (summable_nat_add_iff 70).mpr hm
  refine (tsum_of_norm_bounded hm70.hasSum (fun i => ?_)).trans hmajorant
  have hb' := hb (i + 70)
  push_cast at hb' ⊢
  exact hb'

/-- LEAF Finite comparison step for the small parameter route.  For an absolute twist at most
three quarters and an ordinate in the stated interval, the norm of the seventy term truncation
at the ordinate plus one thousandth is at most three halves times the norm of the truncation at
minus one minus one thousandth. -/
theorem negative_bottom_gaussian_upper_window_low_outer_F6119_series_finite
    (δ : ℝ) (hδ : |δ| ≤ 3 / 4) {t : ℝ} (hlo : -(5 / 4) ≤ t)
    (hhi : t ≤ -(39 / 32)) :
    ‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ + 1 / 1000 ≤
      (3 / 2) * (‖∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ - 1 / 1000) := by
  sorry

/-- LEAF Large parameter endpoint step.  For an absolute twist at least three quarters and an
ordinate from minus five quarters to minus one, the Gaussian Mellin transform differs from its
endpoint main term by at most one sixteenth of the square of the twist times the norm of that
main term. -/
theorem negative_bottom_gaussian_upper_window_low_outer_F6119_main_term_approx
    (δ : ℝ) (hδ : 3 / 4 ≤ |δ|) {u : ℝ} (hlo : -(5 / 4) ≤ u) (hhi : u ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) -
        Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
            (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ ≤
      (1 / (16 * δ ^ 2)) * ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
            (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  sorry

/-- LEAF Large parameter main term comparison step.  For an absolute twist at least three
quarters and an ordinate in the stated interval, the endpoint main terms with the relative
error allowance one sixteenth of the square of the twist fit inside the factor three halves. -/
theorem negative_bottom_gaussian_upper_window_low_outer_F6119_main_term_compare
    (δ : ℝ) (hδ : 3 / 4 ≤ |δ|) {t : ℝ} (hlo : -(5 / 4) ≤ t)
    (hhi : t ≤ -(39 / 32)) :
    (1 + 1 / (16 * δ ^ 2)) *
        ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
            (-((1 / 2 : ℂ) + (t : ℝ) * Complex.I))‖ ≤
      (3 / 2) * (1 - 1 / (16 * δ ^ 2)) *
        ‖Complex.Gamma ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
            (-((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I))‖ := by
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hδ
    norm_num at hδ
  have he := s95_exp_neg_one_small
  have hsq : 9 / 16 ≤ δ ^ 2 := by
    have hab := sq_abs δ
    nlinarith [abs_nonneg δ]
  have hε0 : 0 ≤ 1 / (16 * δ ^ 2) := by positivity
  have hε1 : 1 / (16 * δ ^ 2) ≤ 1 / 9 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * δ ^ 2)).mpr
    nlinarith
  have hnum : (1 + 1 / (16 * δ ^ 2)) ^ 2 * (1 + Real.exp (-1)) ≤
      4 * (1 - 1 / (16 * δ ^ 2)) ^ 2 := by
    nlinarith [hε0, hε1, he]
  have h := s95_main_term_compare_gen δ (1 / (16 * δ ^ 2)) hδ0 (by linarith)
    hε0 hε1 hnum
  have hthree : (3 / 4 : ℝ) * (2 * (1 - 1 / (16 * δ ^ 2)) *
      ‖Complex.Gamma ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
          (-((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I))‖) =
      (3 / 2) * (1 - 1 / (16 * δ ^ 2)) *
        ‖Complex.Gamma ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
            (-((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I))‖ := by ring
  nlinarith

/-- The comparison on the interval from minus five quarters to minus thirtynine thirtyseconds,
assembled from the small parameter expansion and finite comparison and from the large parameter
endpoint estimate and main term comparison. -/
theorem negative_bottom_gaussian_upper_window_low_outer_F6119 (δ : ℝ) {t : ℝ}
    (hlo : -(5 / 4) ≤ t) (hhi : t ≤ -(39 / 32)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt |δ| (3 / 4) with hδ | hδ
  · have hst := negative_bottom_gaussian_upper_window_low_outer_F6119_series_expansion δ hδ
      (s := (1 / 2 : ℂ) + (t : ℝ) * Complex.I) (by simp)
    have hsr := negative_bottom_gaussian_upper_window_low_outer_F6119_series_expansion δ hδ
      (s := (1 / 2 : ℂ) - Complex.I) (by simp)
    rw [hst, hsr]
    have ht := negative_bottom_gaussian_upper_window_low_outer_F6119_series_tail δ hδ
      ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) (by simp)
    have hr := negative_bottom_gaussian_upper_window_low_outer_F6119_series_tail δ hδ
      ((1 / 2 : ℂ) - Complex.I) (by simp)
    have hf := negative_bottom_gaussian_upper_window_low_outer_F6119_series_finite δ hδ hlo hhi
    set A := ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))
    set B := ∑' n : ℕ, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))
    set SA := ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
        (n.factorial : ℂ) *
      ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
        Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))
    set SB := ∑ n ∈ Finset.range 70, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
        (n.factorial : ℂ) *
      ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
        Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))
    have tA : ‖A‖ ≤ ‖A - SA‖ + ‖SA‖ := norm_le_norm_sub_add _ _
    have tB : ‖SB‖ ≤ ‖SB - B‖ + ‖B‖ := norm_le_norm_sub_add _ _
    rw [norm_sub_rev] at tB
    linarith
  · have hδ' : 3 / 4 ≤ |δ| := by linarith
    have hm : (1 / 2 : ℂ) - Complex.I =
        (1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hm]
    have hε0 : 0 ≤ 1 / (16 * δ ^ 2) := by positivity
    have hε1 : 1 / (16 * δ ^ 2) ≤ 1 / 9 := by
      have hsq : 9 / 16 ≤ δ ^ 2 := by
        have hab := sq_abs δ
        nlinarith [abs_nonneg δ]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * δ ^ 2)).mpr
      nlinarith
    have hat := negative_bottom_gaussian_upper_window_low_outer_F6119_main_term_approx δ hδ'
      (u := t) hlo (by linarith)
    have har := negative_bottom_gaussian_upper_window_low_outer_F6119_main_term_approx δ hδ'
      (u := -1) (by norm_num) le_rfl
    have hcmp := negative_bottom_gaussian_upper_window_low_outer_F6119_main_term_compare δ hδ'
      hlo hhi
    set Mt := Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
          (-((1 / 2 : ℂ) + (t : ℝ) * Complex.I))
    set M1 := Complex.Gamma ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^
          (-((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I))
    have n1 := norm_nonneg M1
    have n2 := norm_nonneg Mt
    have tF : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - Mt‖ + ‖Mt‖ :=
      norm_le_norm_sub_add _ _
    have tM : ‖M1‖ ≤
        ‖M1 - gaussianMellin δ ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)‖ +
          ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)‖ :=
      norm_le_norm_sub_add _ _
    rw [norm_sub_rev] at tM
    have e1 := mul_le_mul_of_nonneg_right hε1 n1
    have e2 := mul_le_mul_of_nonneg_right hε1 n2
    linarith

example : type_of% @negative_bottom_gaussian_upper_window_low_outer_F6119 =
    type_of% @negative_bottom_gaussian_upper_window_low_outer := rfl

end LeanLab.HelfgottMajor.Decomp431a
