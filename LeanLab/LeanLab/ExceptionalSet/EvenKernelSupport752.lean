import LeanLab.ExceptionalSet.OddKernel467

/-!
Brudern and Perelli 1998, page 367 after display 31.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task752

open LeanLab.ExceptionalSet.U1539 (ftR)
open LeanLab.ExceptionalSet.OddKernel467 (evenKernel)
open LeanLab.ExceptionalSet.KernelTransform264 (weight weight_one weight_zero)

/-- The Fourier transform of the shifted kernel is nonzero exactly between minus one and zero. -/
theorem even_kernel_transform_support (Δ : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ < 1) :
    Function.support (ftR (evenKernel Δ)) = Set.Ioo (-1) 0 := by
  ext y
  rw [Function.mem_support, OddKernel467.ftR_evenKernel Δ y hΔ hΔ1, Set.mem_Ioo]
  simp only [ne_eq, Complex.ofReal_eq_zero]
  constructor
  · intro h
    constructor
    · by_contra! hy
      exact h (weight_zero hΔ hΔ1 (le_abs.mpr (Or.inr (by linarith))))
    · by_contra! hy
      exact h (weight_zero hΔ hΔ1 (le_abs.mpr (Or.inl (by linarith))))
  · rintro ⟨hlo, hhi⟩
    have hdist : |2 * y + 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    by_cases hp : |2 * y + 1| ≤ 1 - Δ
    · rw [weight_one hΔ hΔ1 hp]
      exact one_ne_zero
    · have hw : 0 < 1 - Δ := by linarith
      have hs : 1 ≤ |(2 * y + 1) / (1 - Δ)| := by
        rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
        exact (not_le.mp hp).le
      rw [weight, max_eq_right (sub_nonneg.mpr hdist.le),
        max_eq_left (sub_nonpos.mpr hs), mul_zero, sub_zero]
      exact (mul_pos (one_div_pos.mpr hΔ) (sub_pos.mpr hdist)).ne'


/-- Reflection gives the exact nonzero set for the odd-floor kernel in display 30. -/
theorem odd_kernel_transform_support (Δ : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ < 1) :
    Function.support (ftR (fun α => evenKernel Δ (-α))) = Set.Ioo 0 1 := by
  have hreflect (y : ℝ) :
      ftR (fun α => evenKernel Δ (-α)) y = ftR (evenKernel Δ) (-y) := by
    rw [Decomp404b.ftR_eq_fourier, Decomp404b.ftR_eq_fourier,
      ← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg]
  ext y
  have hmem : (-y) ∈ Function.support (ftR (evenKernel Δ)) ↔ -1 < -y ∧ -y < 0 := by
    rw [even_kernel_transform_support Δ hΔ hΔ1, Set.mem_Ioo]
  rw [Function.mem_support, hreflect, ← Function.mem_support, hmem, Set.mem_Ioo]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith

end LeanLab.ExceptionalSet.Task752
