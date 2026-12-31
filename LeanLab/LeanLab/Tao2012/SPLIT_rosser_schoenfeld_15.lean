import LeanLab.Tao2012.Decomp1555b

namespace LeanLab.Tao2012.Decomp1555

open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- LEAF. Step one: the totient factorisation identity, writing n divided by phi n as the product of p over p minus one over the distinct prime factors of n. -/
theorem rs15_totient_product (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / Nat.totient n =
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  sorry

/-- LEAF. Step two: the extremal comparison of the prime factor product with the product over the first as many primes, where the count is the number of distinct prime factors of n. -/
theorem rs15_extremal_product (n : ℕ) (hn : 3 ≤ n) :
    (Nat.nth Nat.Prime (n.primeFactors.card - 1)).Prime ∧
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
        ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (n.primeFactors.card - 1)),
          (p : ℝ) / ((p : ℝ) - 1) := by
  sorry

/-- LEAF. Step three: the primorial of the largest selected prime is at most n, and for n at least 56 the real logarithm of n is at least four. -/
theorem rs15_primorial_domain (n : ℕ) (hn : 56 ≤ n) :
    primorial (Nat.nth Nat.Prime (n.primeFactors.card - 1)) ≤ n ∧
      4 ≤ log (n : ℝ) := by
  sorry

/-- LEAF. Step four: the analytic Mertens product estimate for the primorial range, bounding the product over primes up to Q by the logarithmic expression for every real y at least four and at least the log primorial. -/
theorem rs15_product_estimate (Q : ℕ) (hQ : Q.Prime) (y : ℝ)
    (hy4 : 4 ≤ y) (hy : log (primorial Q : ℝ) ≤ y) :
    ∏ p ∈ Nat.primesLE Q, (p : ℝ) / ((p : ℝ) - 1) <
      exp eulerMascheroniConstant * log y + 2.50637 / log y := by
  sorry

/-- LEAF. Step five: the finite base range, the target bound for every n from three up to 55. -/
theorem rs15_small_range (n : ℕ) (hn3 : 3 ≤ n) (hn56 : n < 56) :
    (n : ℝ) / Nat.totient n <
      exp eulerMascheroniConstant * log (log n) + 2.50637 / log (log n) := by
  sorry

/-- The split assembly: the target statement follows from the five leaves. -/
theorem rosser_schoenfeld_15_split {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 223092870) :
    (n : ℝ) / Nat.totient n <
      exp eulerMascheroniConstant * log (log n) + 2.50637 / log (log n) := by
  by_cases hsmall : n < 56
  · exact rs15_small_range n hn hsmall
  · have hn56 : 56 ≤ n := by omega
    have hid := rs15_totient_product n hn
    obtain ⟨hQprime, hprod_le⟩ := rs15_extremal_product n hn
    obtain ⟨hprima_le, hlog4⟩ := rs15_primorial_domain n hn56
    have hlogprim : log (primorial (Nat.nth Nat.Prime (n.primeFactors.card - 1)) : ℝ) ≤
        log (n : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (primorial_pos (Nat.nth Nat.Prime (n.primeFactors.card - 1)))
      · exact_mod_cast hprima_le
    have hest := rs15_product_estimate (Nat.nth Nat.Prime (n.primeFactors.card - 1))
      hQprime (log (n : ℝ)) hlog4 hlogprim
    calc
      (n : ℝ) / Nat.totient n
          = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := hid
      _ ≤ ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (n.primeFactors.card - 1)),
            (p : ℝ) / ((p : ℝ) - 1) := hprod_le
      _ < exp eulerMascheroniConstant * log (log (n : ℝ)) +
            2.50637 / log (log (n : ℝ)) := hest

end LeanLab.Tao2012.Decomp1555
