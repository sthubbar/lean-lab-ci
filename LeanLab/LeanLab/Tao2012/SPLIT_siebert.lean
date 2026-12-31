/-
Split of the dimension two weighted sieve bound `siebert` in Tao2012/Decomp1555a.lean.

The proof is cut into six steps: the empty tiny range below five, the finite middle
range from five to eight, the empty range of long shifts, nonnegativity of the right
side, the explicit-error dimension two Selberg upper bound for the large range, and
the elementary comparison of the logarithmic coefficient. The assembly
`siebert_split` is short and carries no `sorry`.
AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.Tao2012.Decomp1555a

namespace LeanLab.Tao2012.Decomp1555

open Real Finset MeasureTheory
open scoped ComplexConjugate
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- LEAF. Step one: the tiny range below five. For `1 < x < 5` and positive even `k`,
no prime `p` can have `p` and `p + k` both prime with `p + k <= x`: the only candidate
below five would give `p = 3`, `k = 2`, `p + k = 5 > x`, and `p = 2` never pairs with
positive even `k`. Hence the count is zero. -/
theorem siebert_count_small {x : ℝ} (hx : 1 < x) (h5 : x < 5) {k : ℕ} (hk : 0 < k)
    (hke : Even k) : twinCount x k = 0 := by
  sorry

/-- LEAF. Step two: the finite middle range `5 <= x < 8`. Here the floor of `x` is at
most seven, and direct inspection of the few possible prime pairs `(3, 5)`, `(5, 7)`,
`(3, 7)` gives at most two pairs, while the right side is at least `19` because the
logarithmic factor `x / log x ^ 2` is at least `1.84` on this interval and the
singular factor is at least one. -/
theorem siebert_mid_range {x : ℝ} (hx5 : 5 ≤ x) (hx8 : x < 8) {k : ℕ} (hk : 0 < k)
    (hke : Even k) :
    (twinCount x k : ℝ) ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
  sorry

/-- LEAF. Step three: the long shift case `x < k + 2`. A counted prime satisfies
`p >= 2`, so `p + k >= k + 2 > x`, which contradicts the requirement `p + k <= x`;
therefore the count is zero. -/
theorem siebert_shift_out {x : ℝ} (hx : 1 < x) {k : ℕ} (hshift : x < (k : ℝ) + 2) :
    twinCount x k = 0 := by
  sorry

/-- LEAF. Step four: nonnegativity of the right side for `x > 1` and `k > 0`. The twin
constant and the prime factor product are nonnegative and `x / log x ^ 2` is positive,
so the whole expression is nonnegative. -/
theorem siebert_rhs_nonneg {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    0 ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
  sorry

/-- LEAF. Step five: the dimension two Selberg upper bound sieve with an explicit
logarithmic error allowance. For `x >= 8`, positive even `k`, and `k + 2 <= x`, it
bounds the count by `(4 * twinConst + 10 * twinConst * log log x / log x)` times
`x / log x ^ 2` times the singular factor product. This is the analytic sieve estimate
with a generous error term, weaker than the sharp leading constant. -/
theorem siebert_selberg_main {x : ℝ} (hx8 : 8 ≤ x) {k : ℕ} (hk : 0 < k) (hke : Even k)
    (hkx : (k : ℝ) + 2 ≤ x) :
    (twinCount x k : ℝ) ≤
      (4 * twinConst + 10 * twinConst * log (log x) / log x) *
        x / log x ^ 2 * prodFac k := by
  sorry

/-- LEAF. Step six: comparison of the logarithmic coefficient. For `x >= 8`, the
ratio `log (log x) / log x` is at most `1 / e`, which is less than `2 / 5`, so the
explicit error term is at most `4 * twinConst` and the coefficient is at most eight
times the twin constant. -/
theorem siebert_coeff_le {x : ℝ} (hx8 : 8 ≤ x) :
    4 * twinConst + 10 * twinConst * log (log x) / log x ≤ 8 * twinConst := by
  sorry

private lemma siebert_prodFac_nonneg (k : ℕ) : 0 ≤ prodFac k := by
  unfold prodFac
  apply Finset.prod_nonneg
  intro p hp
  split_ifs with h
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := hp_prime.two_le
      omega
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hnum : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hden : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
    exact div_nonneg hnum hden
  · norm_num

/-- Assembly. The target statement follows from the six leaves: split at `x < 5`,
then `x < 8`, then the long shift `k + 2 > x`; in the remaining large range use the
Selberg estimate and multiply its coefficient comparison by the nonnegative factor
`x / log x ^ 2 * prodFac k`. No `sorry` appears in this body. -/
theorem siebert_split {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) (hke : Even k) :
    (twinCount x k : ℝ) ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
  by_cases h5 : x < 5
  · have hzero := siebert_count_small hx h5 hk hke
    rw [hzero]
    simpa using siebert_rhs_nonneg hx hk
  · have hx5 : 5 ≤ x := le_of_not_gt h5
    by_cases h8 : x < 8
    · exact siebert_mid_range hx5 h8 hk hke
    · have hx8 : 8 ≤ x := le_of_not_gt h8
      by_cases hkx : (k : ℝ) + 2 ≤ x
      · have hmain := siebert_selberg_main hx8 hk hke hkx
        have hcoeff := siebert_coeff_le hx8
        have hlog : 0 < log x := Real.log_pos (by linarith)
        have hfac : 0 ≤ x / log x ^ 2 * prodFac k := by
          apply mul_nonneg
          · exact div_nonneg (by linarith) (sq_nonneg (log x))
          · exact siebert_prodFac_nonneg k
        have hmul := mul_le_mul_of_nonneg_right hcoeff hfac
        calc
          (twinCount x k : ℝ) ≤
              (4 * twinConst + 10 * twinConst * log (log x) / log x) *
                x / log x ^ 2 * prodFac k := hmain
          _ = (4 * twinConst + 10 * twinConst * log (log x) / log x) *
                (x / log x ^ 2 * prodFac k) := by ring
          _ ≤ (8 * twinConst) * (x / log x ^ 2 * prodFac k) := hmul
          _ = 8 * twinConst * x / log x ^ 2 * prodFac k := by ring
      · have hxlt : x < (k : ℝ) + 2 := lt_of_not_ge hkx
        have hzero := siebert_shift_out hx hxlt
        rw [hzero]
        simpa using siebert_rhs_nonneg hx hk

end LeanLab.Tao2012.Decomp1555
