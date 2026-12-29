/-
MMS https://arxiv.org/abs/1610.02017v2, pages 11 to 12.
Split the reference mean from the short interval Fourier transfer.
The explicit smooth profile is one permitted choice of the paper g1.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp379c

namespace LeanLab.Ternary.MMS.Task379

/-- LEAF. The long interval mean has a fixed density below 2.9.
MMS page 11 bottom Buchstab integral display and page 12 first paragraph.
The proof uses the prime number theorem and the triple Buchstab integral.
The density is fixed before the tolerance and before x.
CONDITIONAL on Task581.compositeMean_limit, Task581.cofactorMean_uniform
and Task581.Feed1122.shortIntervalPNT_scaled. -/
theorem harman_reference_mean :
    ∃ αp : ℝ, 0 < αp ∧ αp < 2.9 ∧
      ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        |referenceMean x - αp| ≤ δ := by
  exact harman_reference_mean_of_leaves

/-- LEAF. The reference mean transfers to the short interval Fourier condition.
MMS page 11 Proposition 5.1, page 12 unsmoothing displays, and its proofs
in sections 5.1 to 5.3, pages 13 to 27.
Only the limiting mean is assumed. Its evaluation and its numerical bound
are excluded from this leaf. The paper explicitly permits the lopsided interval.
CONDITIONAL on smoothed_fourier_reference. -/
theorem harman_fourier_of_reference_mean (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (αp : ℝ)
    (hmean : ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |referenceMean x - αp| ≤ δ) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Hyp1 θ x αp η (Task361.harmanMajorant x) := by
  exact harman_fourier_of_reference_mean_of_leaves θ hθ hθ1 αp hmean

/-- The exact explicit majorant Fourier input from its two smaller components.
MMS pages 11 and 12. CONDITIONAL ON harman_reference_mean and
harman_fourier_of_reference_mean. -/
theorem harman_fourier_input_decomposed (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) :
    ∃ αp : ℝ, 0 < αp ∧ αp < 2.9 ∧
      ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        Hyp1 θ x αp η (Task361.harmanMajorant x) := by
  obtain ⟨αp, hp, hp29, hmean⟩ := harman_reference_mean
  exact ⟨αp, hp, hp29, harman_fourier_of_reference_mean θ hθ hθ1 αp hmean⟩

end LeanLab.Ternary.MMS.Task379

namespace LeanLab.Ternary.MMS.Task361

/-- The fixed-density Harman Fourier condition from its mean and transfer.
MMS pages 11 and 12. CONDITIONAL on the composite bucket count, the scaled
prime count and the smoothed Fourier estimate. -/
theorem harman_fourier_input (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) :
    ∃ αp : ℝ, 0 < αp ∧ αp < 2.9 ∧
      ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        Hyp1 θ x αp η (harmanMajorant x) := by
  exact Task379.harman_fourier_input_decomposed θ hθ hθ1

end LeanLab.Ternary.MMS.Task361
