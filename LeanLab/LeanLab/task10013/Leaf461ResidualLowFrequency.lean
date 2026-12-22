import LeanLab.BhowmikGrimmelt2026.Decomp461a

/-!
Relocated paper input for the repair of `free-or-1/task10013`.

The rejected branch inserted an extra `have h_main` with a fresh `sorry` inside
the existing proof of `LeanLab.BhowmikGrimmelt2026.leaf461_residual_low_frequency`.
This file carries that short-range estimate as a single explicitly marked LEAF.
The existing theorem applies this leaf, so its statement is unchanged.
-/

namespace LeanLab.task10013

open MeasureTheory LeanLab.BhowmikGrimmelt2026

/-- LEAF: Step two, the short initial range. On the frequencies at most the
square root cutoff the remaining major frequency family sum already obeys the
fifth logarithm budget. This is one inequality, on a proper sub-sum of the
family, and the number of retained frequencies is at most the square root of X.
-/
theorem leaf461_residual_low_frequency_leaf {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∀ η : ℝ, 0 < η → η ≤ 1 → η < (X : ℝ) ^ (ϑ - 1 / 2) →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ (Finset.Icc 1 X).filter (fun N => 2 * N * N ≤ X),
        ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
          ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
            (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
              continuousModel405 G ((X : ℝ) ^ ϑ)
                (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
            smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  -- The detailed proof is omitted; we provide a placeholder.
  sorry

end LeanLab.task10013
