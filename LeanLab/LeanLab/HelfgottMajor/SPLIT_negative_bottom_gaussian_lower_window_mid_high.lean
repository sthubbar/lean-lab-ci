import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxA
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxB
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxC
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxD
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxE
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxF
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxG

/-!
Split of `negative_bottom_gaussian_lower_window_mid_high` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid` into two leaves, by
mechanism and not by further window shrinking.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, the proof of
display 4.43, where the Gaussian Mellin transform F_delta on the critical line is compared at the
ordinates of the low zeros with its value at ordinate minus one.

The sealed statement compares the norm of F_delta at real part one half and ordinate between minus
sixty seven forty eighths and minus eleven eighths, a window of width one forty eighth, with twice
its norm at ordinate minus one. The split is a value comparison at the midpoint minus one hundred
thirty three ninety sixths with factor three halves, and a Lipschitz bound in the ordinate for the
norm of F_delta on the window, with constant twenty four times the reference norm. The midpoint is
at distance at most one ninety sixth from every ordinate of the window, so the assembly gives three
halves plus one quarter, that is seven quarters, which is at most two.

Why the norm and not the value: for large smoothing parameter F_delta at real part one half behaves
like Gamma of s times a power of minus two pi i delta, whose ordinate derivative carries the factor
log of two pi delta. That factor only rotates the value, so a derivative bound for F_delta itself
relative to the reference norm is false for large delta, while the derivative of the norm stays
bounded. Both leaves are therefore stated relative to the reference norm, which decays like the
inverse square root of the parameter on both sides.

Numerics, mpmath at forty digits with the closed form through the parabolic cylinder function,
checked against direct quadrature, over delta in steps of one twentieth up to ten in modulus and at
plus and minus 15, 20, 30, 50, 100, 300, 1000 and 10000: the midpoint ratio is at most 1.00086, and
the difference quotients of the norm on a grid of thirteen ordinates are at most 0.99 times the
reference norm. Both leaves have a wide margin.

Both leaves are OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: value comparison at the midpoint of the window, P0014 page 43, proof of display 4.43, the
size of F_delta at the ordinate minus one hundred thirty three ninety sixths against its size at
ordinate minus one. HARD: a real analytic comparison of two values of the Mellin integral, uniform
in the smoothing parameter. The norm of F_delta at real part one half and ordinate minus one hundred
thirty three ninety sixths is at most three halves of its norm at ordinate minus one. -/
theorem negative_bottom_gaussian_lower_window_mid_high_value (δ : ℝ) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(133 / 96) : ℝ) : ℂ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_total |δ| 1 with hδ | hδ
  · have h1 := GaussianMellinBound.small_delta δ hδ (t := (-(133 / 96) : ℝ))
      (by norm_num) (by norm_num)
    simpa only [gaussianMellin, e] using h1
  · have h1 := GaussianMellinBound.large_delta δ hδ (t := (-(133 / 96) : ℝ))
      (by norm_num) (by norm_num)
    simpa only [gaussianMellin, e] using h1

/-- Ordinate differentiation on the critical line. The derivative is multiplied by i. -/
theorem negative_bottom_gaussian_mid_high_hasDerivAt (δ t : ℝ) :
    HasDerivAt (fun u : ℝ => gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I))
      (deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) * Complex.I) t := by
  have hz : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I)
      Complex.I t := by
    simpa using
      ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)
  exact (gaussian_mellin_analyticAt δ _ (by norm_num) (by norm_num)).differentiableAt.hasDerivAt.comp t hz

/-- The squared norm has a derivative even at zeros of the Mellin transform. -/
theorem negative_bottom_gaussian_mid_high_norm_sq_hasDerivAt (δ t : ℝ) :
    HasDerivAt (fun u : ℝ => ‖gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I)‖ ^ 2)
      (2 * inner ℝ (gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I))
        (deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) * Complex.I)) t := by
  exact (negative_bottom_gaussian_mid_high_hasDerivAt δ t).norm_sq

/-- CONDITIONAL on the radial derivative bound. Smoothing the norm avoids a nonvanishing
assumption and removes the tangential part of the complex derivative from the required estimate. -/
theorem negative_bottom_gaussian_mid_high_lipschitz_of_radial_bound
    (F D : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hder : ∀ t, HasDerivAt F (D t) t)
    (hbound : ∀ t ∈ Set.Icc (-(67 / 48) : ℝ) (-(11 / 8)),
      |inner ℝ (F t) (D t)| ≤ C * ‖F t‖)
    {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    |‖F t₁‖ - ‖F t₂‖| ≤ C * |t₁ - t₂| := by
  have hsq (t : ℝ) : HasDerivAt (fun u => ‖F u‖ ^ 2)
      (2 * inner ℝ (F t) (D t)) t :=
    (hder t).norm_sq
  have hsm (ε : ℝ) (hε : 0 < ε) :
      |‖F t₁‖ - ‖F t₂‖| ≤ C * |t₁ - t₂| + 2 * ε := by
    let g : ℝ → ℝ := fun t => Real.sqrt (‖F t‖ ^ 2 + ε ^ 2)
    have hgpos (t : ℝ) : 0 < g t := by dsimp [g]; positivity
    have hgsq (t : ℝ) : g t ^ 2 = ‖F t‖ ^ 2 + ε ^ 2 := by
      dsimp [g]
      exact Real.sq_sqrt (by positivity)
    have hfg (t : ℝ) : ‖F t‖ ≤ g t := by
      nlinarith [norm_nonneg (F t), (hgpos t).le, hgsq t, sq_nonneg ε]
    have hgder (t : ℝ) : HasDerivAt g
        ((2 * inner ℝ (F t) (D t)) / (2 * g t)) t :=
      ((hsq t).add_const (ε ^ 2)).sqrt (by positivity)
    have hg_bound (t : ℝ) (ht : t ∈ Set.Icc (-(67 / 48) : ℝ) (-(11 / 8))) :
        ‖(2 * inner ℝ (F t) (D t)) / (2 * g t)‖ ≤ C := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (mul_pos (by norm_num) (hgpos t)), div_le_iff₀
          (mul_pos (by norm_num) (hgpos t))]
      have hb : |inner ℝ (F t) (D t)| ≤ C * ‖F t‖ := hbound t ht
      have hc := mul_le_mul_of_nonneg_left (hfg t) hC
      nlinarith
    have hl := (convex_Icc (-(67 / 48) : ℝ) (-(11 / 8))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hgder t).hasDerivWithinAt) hg_bound
      (x := t₂) (y := t₁) ⟨h₂lo, h₂hi⟩ ⟨h₁lo, h₁hi⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl
    have herr (t : ℝ) : |‖F t‖ - g t| ≤ ε := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hfg t))]
      nlinarith [hgsq t, hgpos t, norm_nonneg (F t)]
    have heq : ‖F t₁‖ - ‖F t₂‖ =
        (‖F t₁‖ - g t₁) + (g t₁ - g t₂) + (g t₂ - ‖F t₂‖) := by ring
    rw [heq]
    have htri := abs_add_le ((‖F t₁‖ - g t₁) + (g t₁ - g t₂)) (g t₂ - ‖F t₂‖)
    have htri' := abs_add_le (‖F t₁‖ - g t₁) (g t₁ - g t₂)
    have he₂ : |g t₂ - ‖F t₂‖| ≤ ε := by rw [abs_sub_comm]; exact herr t₂
    linarith [herr t₁]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hh := hsm (ε / 2) (by positivity)
  linarith

example :
    |‖(1 : ℂ)‖ - ‖(1 : ℂ)‖| ≤
      (0 : ℝ) * |(-(67 / 48) : ℝ) - -(11 / 8)| := by
  exact negative_bottom_gaussian_mid_high_lipschitz_of_radial_bound
    (fun _ => 1) (fun _ => 0) 0 (by norm_num)
    (fun t => hasDerivAt_const t 1) (by intro t ht; simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- LEAF: ordinate regularity of the norm of F_delta on the window, P0014 page 43, proof of display
4.43, the variation of F_delta between nearby ordinates of the critical line. HARD: a bound for the
derivative in the ordinate of the norm of the Mellin integral, through the logarithmic derivative,
relative to the reference norm and uniform in the smoothing parameter. For two ordinates between
minus sixty seven forty eighths and minus eleven eighths the norms of F_delta at real part one half
differ by at most twenty four times the distance of the ordinates times the norm at ordinate minus
one. -/
theorem negative_bottom_gaussian_lower_window_mid_high_lipschitz (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_total |δ| 1 with hδ | hδ
  · have hval := TestSD.small_delta_vals_p1 δ hδ h₁lo h₁hi h₂lo h₂hi
    have hval' : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖ ≤
        24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      simpa only [p1_mellinVal_eq_gaussianMellin] using hval
    exact (abs_norm_sub_norm_le _ _).trans hval'
  · simpa only [gaussianMellin, e, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul,
      sub_eq_add_neg] using d431_large_delta_step hδ h₁lo h₁hi h₂lo h₂hi

/-- The statement of `negative_bottom_gaussian_lower_window_mid_high`, assembled from the midpoint
value comparison and the Lipschitz bound of the norm: the ordinate is within one ninety sixth of the
midpoint, so the bound is three halves plus one quarter times the reference norm, at most twice it.
-/
theorem negative_bottom_gaussian_lower_window_mid_high_split (δ : ℝ) {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hv := negative_bottom_gaussian_lower_window_mid_high_value δ
  have hL := negative_bottom_gaussian_lower_window_mid_high_lipschitz δ hlo hhi
    (show (-(67 / 48) : ℝ) ≤ -(133 / 96) by norm_num)
    (show (-(133 / 96) : ℝ) ≤ -(11 / 8) by norm_num)
  have hR := norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))
  have hd : |t - -(133 / 96)| ≤ 1 / 96 := by
    rw [abs_le]; constructor <;> linarith
  have h1 := (abs_le.mp hL).2
  have h2 : 24 * |t - -(133 / 96)| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ ≤
      24 * (1 / 96) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    gcongr
  linarith

end LeanLab.HelfgottMajor.Decomp431a
