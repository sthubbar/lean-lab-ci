import LeanLab.ChirreHagen2025.Audit429

/-!
Leaves for the three analytic inputs of ChirreHagen2025/Decomp429e, moved out of the
existing file by the OMOS-fix repair of branch free-nv-1/task10839. The statements are
the three Decomp429e theorem statements with `zeroTailError` unfolded, so Decomp429e
imports this file and proves its three theorems from these leaves without a cycle.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp429e

open ArithmeticFunction

/-- LEAF: JRT page 3 proof of Lemma 9 and Ramare pages 118 to 120. The corrected
explicit formula transfers the psi error to the weighted Mangoldt sum. The 0.047
term is the verified low-zero contribution. No quantitative psi estimate is
supplied by this leaf. -/
theorem mangoldt_psi_transfer_leaf (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) - Real.log x +
        Real.eulerMascheroniConstant ≤
      |Chebyshev.psi x - x| / x + 0.047 / Real.sqrt x +
        (Real.log (2 * Real.pi) + 0.0001) / x +
        (if Real.log x < 2 * 5.69693 * Real.log (2.44 * 10 ^ 12) ^ 2 then 1.75 / 10 ^ 12
          else (1 + 2 * Real.sqrt (Real.log x / 5.69693)) / (2 * Real.pi) *
            Real.exp (-2 * Real.sqrt (Real.log x / 5.69693))) := by
  sorry

/-- LEAF: JRT page 3 Lemma 7, used in the written Lemma 10 proof on page 4. The
source cites Buthe Theorem 2 for this unconditional finite-range psi bound. It
contains no weighted Mangoldt sum or logarithmic integral. -/
theorem psi_finite_range_leaf (x : ℝ) (hx : 100000 ≤ x) (hxtop : x ≤ 10 ^ 19) :
    |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  sorry

/-- LEAF: JRT page 2 Lemma 6, used in the written Lemma 10 proof on page 4. The
source is Broadbent and collaborators Table 15. This is a pure psi estimate with
no weighted Mangoldt sum. -/
theorem psi_logarithmic_error_leaf (x : ℝ) (hx : 100000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 0.64673 * x / Real.log x ^ 2 := by
  sorry

end LeanLab.ChirreHagen2025.Decomp429e
