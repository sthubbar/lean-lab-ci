import Mathlib

/-!
Subleaves of the three Graham and Dress-Iwaniec-Tenenbaum leaves in
Density637837GrahamLeaves.lean.
Dress, Iwaniec and Tenenbaum 1983, and Graham 1978.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset
open scoped BigOperators

/-- LEAF: Class MEDIUM. Step 1 of mobius_cutoff_energy_t348, Dress, Iwaniec
and Tenenbaum 1983. Uniform upper bound on the Moebius lcm quadratic form
∑_{d1 ≤ t} ∑_{d2 ≤ t} μ(d1) μ(d2) / lcm(d1, d2) for t ≥ 1, controlling the
small-cutoff regime t^2 ≤ m after expanding the floor function. -/
theorem mobius_lcm_quad_form_bound_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ d1 ∈ Icc 1 t, ∑ d2 ∈ Icc 1 t,
        (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) /
          (Nat.lcm d1 d2 : ℝ)) ≤ C := by
  sorry

/-- LEAF: Class MEDIUM. Step 2 of mobius_cutoff_energy_t348, Dress, Iwaniec
and Tenenbaum 1983. Second moment bound in the large-cutoff regime
t < m < t^2, written via complementary divisors e = n / d < m / t < √m. -/
theorem mobius_cutoff_energy_large_t_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ t m : ℕ, 1 ≤ t → t < m → m < t * t →
      (∑ n ∈ Icc 2 m,
        (∑ e ∈ n.divisors.filter (fun e => e * t < n),
          (ArithmeticFunction.moebius (n / e) : ℝ)) ^ 2) ≤ C * (m : ℝ) := by
  sorry

/-- LEAF: Class EASY. Step 1 of graham_bilinear_small_prod_t348, Graham 1978
Section 3 pages 89 to 90. Elementary asymptotic for the Selberg diagonal
main term: ∑_{k ≤ z} μ(k)^2 / φ(k) = log z + O(1) for z ≥ 1. -/
theorem sum_mu_sq_div_totient_asymp_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z →
      |(∑ k ∈ Icc 1 ⌊z⌋₊,
        ((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ)) -
        Real.log z| ≤ C := by
  sorry

/-- LEAF: Class MEDIUM. Step 2 of graham_bilinear_small_prod_t348, Graham 1978
Section 3 pages 89 to 90. Selberg diagonalization error bound: for 1 < z1 ≤ z2,
the diagonalized bilinear form differs from ∑_{k ≤ z1} μ(k)^2 / φ(k) by O(1). -/
theorem graham_selberg_diag_error_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 →
      |(∑ k ∈ Icc 1 ⌊z1⌋₊,
        ((ArithmeticFunction.moebius k : ℝ) ^ 2 * (Nat.totient k : ℝ) / ((k : ℝ) ^ 2)) *
          (∑ r ∈ (Icc 1 ⌊z1 / (k : ℝ)⌋₊).filter (fun r => Nat.Coprime r k),
            (ArithmeticFunction.moebius r : ℝ) * Real.log ((z1 / (k : ℝ)) / (r : ℝ)) / (r : ℝ)) *
          (∑ s ∈ (Icc 1 ⌊z2 / (k : ℝ)⌋₊).filter (fun s => Nat.Coprime s k),
            (ArithmeticFunction.moebius s : ℝ) * Real.log ((z2 / (k : ℝ)) / (s : ℝ)) / (s : ℝ))) -
        (∑ k ∈ Icc 1 ⌊z1⌋₊,
          ((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))| ≤ C := by
  sorry

/-- LEAF: Class EASY. Step 1 of graham_bilinear_large_prod_t348, Graham 1978
Section 4 pages 90 to 93. Second moment of the von Mangoldt function:
∑_{n=2}^m Λ(n)^2 = m log m + O(m) for m ≥ 2. -/
theorem vonMangoldt_sq_sum_asymp_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      |(∑ n ∈ Icc 2 m, (ArithmeticFunction.vonMangoldt n) ^ 2) -
        (m : ℝ) * Real.log (m : ℝ)| ≤ C * (m : ℝ) := by
  sorry

/-- LEAF: Class EASY. Step 2 of graham_bilinear_large_prod_t348, Graham 1978
Section 4 pages 90 to 93. Correlation of the von Mangoldt function with the
upper Moebius tail ∑_{d ∣ n, d > z} μ(d) log(d / z) equals -m log(m / z) + O(m)
for 1 < z ≤ m. -/
theorem vonMangoldt_upper_moebius_tail_asymp_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 < z → ∀ m : ℕ, z ≤ (m : ℝ) →
      |(∑ n ∈ Icc 2 m,
        ArithmeticFunction.vonMangoldt n *
          (∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z))) +
        (m : ℝ) * Real.log ((m : ℝ) / z)| ≤ C * (m : ℝ) := by
  sorry

/-- LEAF: Class MEDIUM. Step 3 of graham_bilinear_large_prod_t348, Graham 1978
Section 4 pages 90 to 93. Bilinear correlation of the upper Moebius tails for
1 < z1 ≤ z2 ≤ m < z1 * z2 equals m log(m / z2) + O(m), where complementary
divisors a = n / d < m / z1 and b = n / e < m / z2 satisfy a * b < m. -/
theorem graham_upper_tail_bilinear_asymp_t351 :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => z1 < (d : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z1)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => z2 < (e : ℝ)),
            (ArithmeticFunction.moebius e : ℝ) * Real.log ((e : ℝ) / z2))) -
          (m : ℝ) * Real.log ((m : ℝ) / z2)| ≤ C * (m : ℝ) := by
  sorry

end LeanLab.LPZ2007.SplitDensity837
