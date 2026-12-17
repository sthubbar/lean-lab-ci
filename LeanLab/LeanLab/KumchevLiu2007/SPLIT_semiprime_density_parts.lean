/-
P0088 page 15, the second term of f2, split for `S7Semiprime.leaf_semiprime_density_integral`.
The discrete density of the products p r near m, the sum over primes p from z0 with p * p at
most m of 1 / (p log(m / p)), is a prime sum over the integer interval from the ceiling of z0
to the integer square root of m, with weight F(n) = 1 / (n log(m / n)). The weighted prime
number theorem, proved in the lab as `BHP1997.LowerShortC165.pnt_weighted` from P0069 page 51
display 5.17, replaces the prime indicator by 1 / log n; comparing the resulting sum of a
decreasing function with its integral gives the integral term of page 15. burst-20261210 S7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_fixed_window_parts
import LeanLab.KumchevLiu2007.SPLIT_semiprime_density_proofs

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Density

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: P0088 page 15, the prime number theorem step for the second term of f2, by the lab's
`BHP1997.LowerShortC165.pnt_weighted`, P0069 page 51 display 5.17, with A large in terms of B,
ambient scale Y ^ (1/4) at least the square root of m, and weight F(n) = 1 / (n log(m / n)),
which on the interval is positive and decreasing, so its bound M and total variation V are at
most F at the ceiling of z0, of size (log X ^ B) ^ 2 over Y ^ (1/4) log Y. Class MEDIUM. -/
theorem leaf_density_pnt_weighted (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) *
              (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  exact S7DensityProof.density_pnt_weighted_proved B ε hB hε hε'

/-- LEAF: P0088 page 15, the integral term of f2: the function 1 / (t log t log(m / t)) is
positive and decreasing on the range from z0 to sqrt m, so its sum over the integers from the
ceiling of z0 to the integer square root of m differs from its integral from z0 to sqrt m by
at most twice its value near z0, which is below (log X ^ B) ^ (-2) for large X. Class MEDIUM. -/
theorem leaf_density_riemann_sum (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            1 / Real.log (n : ℝ) * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  exact S7DensityProof.density_riemann_sum_proved B ε hB hε hε'

/-- P0088 page 15, the exact statement of `S7Semiprime.leaf_semiprime_density_integral`, from
`density_eq_interval_sum`, `leaf_density_pnt_weighted` and `leaf_density_riemann_sum` by the
triangle inequality. CONDITIONAL ON `leaf_density_pnt_weighted` and
`leaf_density_riemann_sum`. -/
theorem semiprime_density_integral_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_density_pnt_weighted B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_density_riemann_sum B ε hB hε hε'
  refine ⟨C1 + C2, max X1 X2, by positivity, ?_⟩
  intro X hX m hm
  have ha := h1 X ((le_max_left _ _).trans hX) m hm
  have hb := h2 X ((le_max_right _ _).trans hX) m hm
  rw [density_eq_interval_sum]
  set S := Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m)
  set F : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log ((m : ℝ) / n))
  have hsplit : (∑ n ∈ S, LeanLab.BHP1997.Decomp132.primeWeight n * F n) =
      (∑ n ∈ S, (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) * F n) +
        ∑ n ∈ S, 1 / Real.log (n : ℝ) * F n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  have : (C1 + C2) * (Real.log X ^ B) ^ (-2 : ℤ) =
      C1 * (Real.log X ^ B) ^ (-2 : ℤ) + C2 * (Real.log X ^ B) ^ (-2 : ℤ) := by ring
  rw [this]
  exact add_le_add ha hb

/-- The twin check against the S7 density leaf. -/
example : type_of% @semiprime_density_integral_of_parts =
    type_of% @S7Semiprime.leaf_semiprime_density_integral := rfl

/-- The two reused estimates have the exact types of their predecessor leaves. -/
example : type_of% @S7DensityProof.density_pnt_weighted_proved =
    type_of% @leaf_density_pnt_weighted := rfl

example : type_of% @S7DensityProof.density_riemann_sum_proved =
    type_of% @leaf_density_riemann_sum := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S7Density

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Density.density_eq_interval_sum
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Density.semiprime_density_integral_of_parts
