/-
New file carrying the one remaining analytic step of
`leaf_section4Block_positive_large_mean_square_n_high` in
LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_positive_large.

The existing file keeps the full reduction: the exponent region case split, the reversed
height interval branch for epsilon at least 27/40 with C = 0 and X = 1, and the proved
divisor-mass majorants section4Block_norm_le_divisor_mass and
section4Block_mean_square_le_divisor_mass. The single missing estimate for
0 < epsilon < 27/40 is moved here as a LEAF theorem, and the existing statement
leaf_section4Block_positive_large_mean_square_n_high is proved from it without a sorry.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value

import LeanLab.BHP1997.Decomp312aSupplyAdd

namespace LeanLab.BHP1997.Decomp528a

open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- LEAF: P0069 Baker Harman Pintz 1997, display 4.1 on page 24 and the block of pages 26
and 27: the continuous L2 mean-square bound for the tapered block at positive height in the
region n at least 0.225 with 0 < epsilon < 27/40. For all B >= 0, A > 0, exponent pairs in
that region and divisor-bounded families a, b, there are C and X with 0 <= C such that for
x at least X, every modulus q up to (log x)^A and every character chi mod q, the squared
L2 norm of the twisted block polynomial is at most (C x^(1/4) (log x)^(-A))^2. OPEN. -/
theorem leaf_section4Block_positive_large_mean_square_n_high_small
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hn225 : 0.225 ≤ n)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hεsmall : ε < 27 / 40) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  sorry

end LeanLab.BHP1997.Decomp528a
