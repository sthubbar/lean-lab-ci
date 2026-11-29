import LeanLab.HelfgottMajor.PVThreeFifths726
import LeanLab.HelfgottMajor.Residue123

/-!
P0014 page 37 display 4.22 for the actual partial character sum maximum.
The half modulus bound is already proved in Residue123. The explicit PV bound of
display 4.20 remains an input. No finite GRH premise is assumed or discharged here.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PVThreeFifthsCharacter726
open Real

/-- P0014 pages 36 and 37 displays 4.20 and 4.22. CONDITIONAL ON the displayed
PV budget for this character. The character sum maximum is at most twice q to the
power three fifths. The half modulus bound is supplied by an existing clean theorem. -/
theorem char_sum_max_le_two_three_fifths_of_pv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hpv : (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      if χ (-1) = 1 then
        2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q
      else
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q) :
    (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      2 * (q : ℝ) ^ (3 / 5 : ℝ) := by
  apply PVThreeFifths726.three_fifths_of_budgets (q : ℝ) _
    (by exact_mod_cast NeZero.pos q)
    (Residue123.charSumMax_le_half χ (Residue123.ne_one_of_isPrimitive χ hχ hq))
  by_cases heven : χ (-1) = 1
  · exact Or.inl (by simpa [heven] using hpv)
  · exact Or.inr (by simpa [heven] using hpv)

end LeanLab.HelfgottMajor.PVThreeFifthsCharacter726
