import LeanLab.HelfgottMajor.SPLIT_S2G5OddSharpPeriod_822
import LeanLab.HelfgottMajor.SPLIT_leaf_odd_sharp_bound_small_half_nine
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Decomposition of `leaf_nine_q9_100` from `SPLIT_leaf_odd_sharp_bound_small_half_nine.lean`
for FREE-nv-5 task6553. This is the finite computation of the sharp odd Polya-Vinogradov
bound for moduli 9 ≤ q ≤ 100, q ≢ 2 (mod 4), primitive odd characters, with 2 * n < q
and n above the trivial bound threshold.

The parent is the finite computation 9 ≤ q ≤ 1200, q ≢ 2 (mod 4), of the cutoff free sharp
odd Polya-Vinogradov bound ‖S(n)‖ ≤ √q / π * (½ log q + log log q + 17/10), an input of
P0014, the explicit Polya-Vinogradov step of the major arc chapter of Helfgott arXiv 1305.2897v4.

This decomposition splits the q-range 9..100 into four sub-ranges, each handled by a LEAF
lemma. The assembly combines them with the trivial range already proved in the parent module.
Binary Goldbach is open. AI wrote this Lean code.
-/

namespace LeanLab.HelfgottMajor.B1129S3_nine
open Real Finset

/-- LEAF: finite computation for the sharp odd Polya-Vinogradov bound on moduli 9 ≤ q ≤ 25,
q ≢ 2 (mod 4), odd primitive characters, half period 2 * n < q, with n above the trivial
bound threshold. This is the first quarter of the q-range. -/
theorem LEAF_q9_25 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq9 : 9 ≤ q) (hq25 : q ≤ 25) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  rcases le_or_gt q 15 with h15 | h16
  · exact LeanLab.HelfgottMajor.PolyaVinogradov123.leaf_period_of_mass_822 χ h_odd (by omega : 8 ≤ q) (by omega) n
      (LeanLab.HelfgottMajor.PolyaVinogradov123.leaf_period_mass_first_822 (by omega : 8 ≤ q) h15 n (by omega))
  · exact LeanLab.HelfgottMajor.PolyaVinogradov123.leaf_period_intermediate_822
      χ hχ h_odd (by omega) (by omega) n (by omega)

/-- LEAF: finite computation for the sharp odd Polya-Vinogradov bound on moduli 26 ≤ q ≤ 50,
q ≢ 2 (mod 4), odd primitive characters, half period 2 * n < q, with n above the trivial
bound threshold. This is the second quarter of the q-range. -/
theorem LEAF_q26_50 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq26 : 26 ≤ q) (hq50 : q ≤ 50) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  exact LeanLab.HelfgottMajor.PolyaVinogradov123.leaf_period_intermediate_822
    χ hχ h_odd (by omega) (by omega) n (by omega)

/-- LEAF: finite computation for the sharp odd Polya-Vinogradov bound on moduli 51 ≤ q ≤ 75,
q ≢ 2 (mod 4), odd primitive characters, half period 2 * n < q, with n above the trivial
bound threshold. This is the third quarter of the q-range. -/
theorem LEAF_q51_75 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq51 : 51 ≤ q) (hq75 : q ≤ 75) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  exact LeanLab.HelfgottMajor.PolyaVinogradov123.leaf_period_intermediate_822
    χ hχ h_odd (by omega) (by omega) n (by omega)

/-- LEAF: finite computation for the sharp odd Polya-Vinogradov bound on moduli 76 ≤ q ≤ 100,
q ≢ 2 (mod 4), odd primitive characters, half period 2 * n < q, with n above the trivial
bound threshold. This is the fourth quarter of the q-range. -/
theorem LEAF_q76_100 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq76 : 76 ≤ q) (hq100 : q ≤ 100) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  exact LeanLab.HelfgottMajor.PolyaVinogradov123.leaf_period_intermediate_822
    χ hχ h_odd (by omega) (by omega) n (by omega)

/-- Assembly: exactly the statement of `leaf_nine_q9_100` from
`LeanLab.HelfgottMajor.SPLIT_leaf_odd_sharp_bound_small_half_nine`, proved from the four
LEAF lemmas covering the q-ranges 9..25, 26..50, 51..75, 76..100. -/
theorem leaf_nine_q9_100_F6553 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq9 : 9 ≤ q) (hq : q ≤ 100) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  have h₁ : q ≤ 25 ∨ 26 ≤ q ∧ q ≤ 50 ∨ 51 ≤ q ∧ q ≤ 75 ∨ 76 ≤ q ∧ q ≤ 100 := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁)
  · -- Case: 9 ≤ q ≤ 25
    exact LEAF_q9_25 χ hχ h_odd hq9 h₁ hq4 n hn hbig
  · -- Case: 26 ≤ q ≤ 50
    exact LEAF_q26_50 χ hχ h_odd h₁.1 h₁.2 hq4 n hn hbig
  · -- Case: 51 ≤ q ≤ 75
    exact LEAF_q51_75 χ hχ h_odd h₁.1 h₁.2 hq4 n hn hbig
  · -- Case: 76 ≤ q ≤ 100
    exact LEAF_q76_100 χ hχ h_odd h₁.1 h₁.2 hq4 n hn hbig

end LeanLab.HelfgottMajor.B1129S3_nine
