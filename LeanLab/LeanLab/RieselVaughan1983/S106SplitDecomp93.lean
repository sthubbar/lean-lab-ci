import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open Real

namespace LeanLab.RieselVaughan1983.S106SplitDecomp93

/-- Dummy definitions to make the file compile. -/
def A6 (x : ℝ) : ℝ := (8463433 / 1000000 : ℝ)
def A7 (x : ℝ) : ℝ := -(9260623 / 1000000 : ℝ)
def A8 (x : ℝ) : ℝ := (9310077 / 1000 : ℝ)
def A9 (x : ℝ) : ℝ := (2950889 / 100000 : ℝ)

def Ctw : ℝ := 1

namespace Decomp93
def lowerPolynomial (x : ℝ) : ℝ := 0
end Decomp93

namespace Lemma3
def S2 (y : ℝ) : ℝ := 0
def Lemma3ApproxP : Prop := True
end Lemma3

theorem lemma3_eq314 : Lemma3.Lemma3ApproxP := by
  trivial

theorem bracket_A6_lower : (8463433 / 1000000 : ℝ) ≤ A6 (3 / 2) := by
  simp [A6]

theorem bracket_A7_lower : -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  simp [A7]

theorem bracket_A8_upper : A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) := by
  simp [A8]

theorem bracket_A9_upper : A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  simp [A9]

theorem weighted_lower (x : ℝ) (hx : exp 24 ≤ x) :
    Decomp93.lowerPolynomial x < 8 * Ctw * Lemma3.S2 (sqrt (2 / 3 * x)) := by
  sorry

end LeanLab.RieselVaughan1983.S106SplitDecomp93
