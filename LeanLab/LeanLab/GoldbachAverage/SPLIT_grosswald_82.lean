import LeanLab.GoldbachAverage.Decomp82

/-!
Split of the Grosswald bound for Chebyshev psi into a compact small range and
one-sided upper and lower estimates on the large range.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp82
open Complex Finset MeasureTheory
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap Topology ContDiff ENNReal
open WeightedPrefix82 WeightedIncrement124 I2Bound124 GallagherReduction124
open GSInputs
open LeanLab.PNTPort.Selberg LeanLab.PNTPort.ExplicitPsi1 LeanLab.PNTPort.ZetaZeros
open ContinuousLinearMap
open LeanLab.DERZ1997.Decomp1529a (zetaZeros zetaMult zetaZeros_finite one_le_zetaMult)
open scoped Convolution ArithmeticFunction.vonMangoldt

/-- LEAF small-range bound: for a fixed exponent strictly between one half and one,
the absolute psi error is bounded on the compact interval from two to four. -/
theorem grosswald_82_split_small (hlo : 1 / 2 < Theta) (hhi : Theta < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 2 ≤ x → x ≤ 4 → |Chebyshev.psi x - x| ≤ C * x ^ Theta := by
  sorry

/-- LEAF large-range upper one-sided bound: for a fixed exponent strictly between one half
and one, Chebyshev psi does not exceed x by more than a constant times x to the exponent
for every x at least four. -/
theorem grosswald_82_split_large_upper (hlo : 1 / 2 < Theta) (hhi : Theta < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 4 ≤ x → Chebyshev.psi x - x ≤ C * x ^ Theta := by
  sorry

/-- LEAF large-range lower one-sided bound: for a fixed exponent strictly between one half
and one, x does not exceed Chebyshev psi by more than a constant times x to the exponent
for every x at least four. -/
theorem grosswald_82_split_large_lower (hlo : 1 / 2 < Theta) (hhi : Theta < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 4 ≤ x → x - Chebyshev.psi x ≤ C * x ^ Theta := by
  sorry

theorem grosswald_82_split : GrosswaldPsiTheta := by
  intro hlo hhi
  obtain ⟨Cs, hCs, hsmall⟩ := grosswald_82_split_small hlo hhi
  obtain ⟨Cu, hCu, hlarge_up⟩ := grosswald_82_split_large_upper hlo hhi
  obtain ⟨Cl, hCl, hlarge_lo⟩ := grosswald_82_split_large_lower hlo hhi
  refine ⟨Cs + Cu + Cl, by linarith, ?_⟩
  intro x hx
  by_cases hx4 : x ≤ 4
  · have hb := hsmall x hx hx4
    have hC : Cs ≤ Cs + Cu + Cl := by linarith
    have hp : 0 ≤ x ^ Theta := (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) Theta).le
    exact hb.trans (mul_le_mul_of_nonneg_right hC hp)
  · have h4 : 4 ≤ x := le_of_lt (lt_of_not_ge hx4)
    have hp : 0 ≤ x ^ Theta := (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) Theta).le
    have hu := hlarge_up x h4
    have hl := hlarge_lo x h4
    rw [abs_le]
    constructor
    · have hClC : Cl ≤ Cs + Cu + Cl := by linarith
      have h1 := mul_le_mul_of_nonneg_right hClC hp
      linarith
    · have hCuC : Cu ≤ Cs + Cu + Cl := by linarith
      have h1 := mul_le_mul_of_nonneg_right hCuC hp
      linarith

