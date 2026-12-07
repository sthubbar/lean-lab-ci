import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_center

/-!
Split of `negative_bottom_gaussian_lower_window_mid_center_value` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_center`, CITED.

The sealed statement compares the norm of the Gaussian Mellin transform at real part one half and
ordinate minus forty five thirty seconds with three halves of its norm at ordinate minus one,
page 43, the proof of display 4.43.

The proof below splits the value comparison into the triangle inequality for the two values and
one remaining ordinate step estimate. The triangle inequality leaf is proved. The ordinate step
leaf is the analytic core of the comparison and is left open for the next worker. The assembly
has no sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: triangle inequality for the midpoint value against the reference value. The norm at
ordinate minus forty five thirty seconds is at most the norm at ordinate minus one plus the norm
of their difference. One norm estimate, no analysis of the Mellin integral. -/
theorem leaf_mid_triangle_F6950 (δ : ℝ) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ ≤
    ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
      gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have h₁ : ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
      ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    calc
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ =
          ‖(gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
              gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)) +
              gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
        have h : gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) =
            (gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
              gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)) +
              gaussianMellin δ ((1 / 2 : ℂ) - Complex.I) := by ring
        rw [h]
      _ ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
          gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := add_norm _ _
  calc
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
      ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := h₁
    _ = ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by add_comm

/-- LEAF: ordinate step estimate for the midpoint value comparison. Moving from ordinate minus one
to minus forty five thirty seconds changes the Gaussian Mellin value by at most one half of the
reference norm at ordinate minus one. This estimate is the analytic core of the value comparison
at the midpoint and remains open for the next worker. -/
theorem leaf_mid_diff_half_F6950 (δ : ℝ) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
      gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ ≤
    (1 / 2 : ℝ) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- Assembly of the midpoint value comparison from the triangle inequality leaf and the ordinate
step leaf. The triangle inequality gives the norm at the midpoint as the reference norm plus the
change, and the ordinate step leaf bounds that change by one half of the reference norm, so the
total is three halves of the reference norm. No sorry. -/
theorem negative_bottom_gaussian_lower_window_mid_center_value_F6950 (δ : ℝ) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have h₁ : ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    exact leaf_mid_triangle_F6950 δ
  have h₂ : ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
      gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ ≤
      (1 / 2 : ℝ) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    exact leaf_mid_diff_half_F6950 δ
  calc
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(45 / 32) : ℝ) : ℂ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := h₁
    _ ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ + (1 / 2 : ℝ) *
        ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by gcongr
    _ = (3 / 2 : ℝ) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by ring

end LeanLab.HelfgottMajor.Decomp431a
