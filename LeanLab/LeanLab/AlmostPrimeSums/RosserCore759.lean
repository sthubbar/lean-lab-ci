/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
The unchanged Rosser definitions and shared finite identities from Decomp1527b.
-/
import LeanLab.AlmostPrimeSums.Decomp1527a
import LeanLab.PNTSieve.BrunBlocksRel

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Finset Real ArithmeticFunction BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a
open LeanLab.PNTSieve.Bonferroni
attribute [local instance] Classical.propDecidable

/-- The prime factors of `d` in decreasing order `p₁ > p₂ > ⋯ > p_r`. -/
noncomputable def decPrimes (d : ℕ) : List ℕ := d.primeFactors.sort (· ≥ ·)

/-- Rosser's weights with `β = 2` and level `D`: `λ_d = μ(d)` if `d = p₁⋯p_r` is squarefree,
`p₁ > ⋯ > p_r`, and `p₁⋯p_{m-1} p_m³ < D` for every `m` odd (upper, `upper = true`) or every
`m` even (lower, `upper = false`); else `0`. In the code `m` is 0-indexed, so "odd `m`" is
`m % 2 = 0`. Iwaniec-Kowalski (6.30). -/
noncomputable def rosserWeight (D : ℝ) (upper : Bool) (d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ m < (decPrimes d).length, (upper = true ↔ m % 2 = 0) →
      (((decPrimes d).take m).prod : ℝ) * ((decPrimes d).getD m 0 : ℝ) ^ 3 < D
  then (ArithmeticFunction.moebius d : ℝ) else 0

/-- The linear sieve density condition `Ω₁(K)`: for `2 ≤ w < w'`,
`∏_{p ∣ P, w ≤ p < w'} (1 - g(p))⁻¹ ≤ (log w'/log w)(1 + K/log w)`.
Iwaniec-Kowalski (6.34) with `κ = 1`; Halberstam-Richert `(Ω₂(1))`, `(Ω₂(κ))` p. 142. -/
def LinearDensity (s : BoundingSieve) (K : ℝ) : Prop :=
  ∀ w w' : ℝ, 2 ≤ w → w < w' →
    ∏ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
      (1 - s.nu p)⁻¹ ≤ log w' / log w * (1 + K / log w)

/-- Taking logarithms of the density product bounds the sum of local densities
on a prime interval. Derived block input from IK equation 6.34 and HR p. 142. -/
theorem linearDensity_interval_sum (s : BoundingSieve) (K : ℝ) (hK : 0 ≤ K) (h : LinearDensity s K)
    (w w' : ℝ) (hw : 2 ≤ w) (hww' : w < w') :
    ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), s.nu p ≤
      Real.log (Real.log w' / Real.log w) + K / Real.log w := by
  let Q := s.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hfac : ∀ p ∈ Q, 0 < 1 - s.nu p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    exact sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp')
      (Nat.dvd_of_mem_primeFactors hp'))
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw' : 0 < Real.log w' := Real.log_pos (by linarith)
  have hratio : 0 < Real.log w' / Real.log w := div_pos hlw' hlw
  have hfactor : 0 < 1 + K / Real.log w := by positivity
  calc
    (∑ p ∈ Q, s.nu p) ≤ ∑ p ∈ Q, Real.log (1 - s.nu p)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Real.log_inv]
      have hh := Real.log_le_sub_one_of_pos (hfac p hp)
      linarith
    _ = Real.log (∏ p ∈ Q, (1 - s.nu p)⁻¹) :=
      (Real.log_prod (fun p hp => inv_ne_zero (ne_of_gt (hfac p hp)))).symm
    _ ≤ Real.log (Real.log w' / Real.log w * (1 + K / Real.log w)) := by
      apply Real.log_le_log (Finset.prod_pos fun p hp => inv_pos.mpr (hfac p hp))
      exact h w w' hw hww'
    _ = Real.log (Real.log w' / Real.log w) + Real.log (1 + K / Real.log w) :=
      Real.log_mul hratio.ne' hfactor.ne'
    _ ≤ Real.log (Real.log w' / Real.log w) + K / Real.log w := by
      have hh := Real.log_le_sub_one_of_pos hfactor
      linarith

/-- Reindex squarefree divisors by subsets of the sifting primes.
Mathlib supplies the squarefree divisor sum identity. This is the finite bridge
between the sieve notation on BJS p. 4 and the lab block main sums. -/
theorem sum_divisors_primeFactors_eq_powerset (s : BoundingSieve) (F : Finset ℕ → ℝ) :
    (∑ d ∈ s.prodPrimes.divisors, F d.primeFactors) =
      ∑ S ∈ s.prodPrimes.primeFactors.powerset, F S := by
  have hh := Nat.sum_divisors_filter_squarefree
    (f := fun d => F d.primeFactors) s.prodPrimes_ne_zero
  rw [Nat.divisors_filter_squarefree_of_squarefree s.prodPrimes_squarefree, Nat.factors_eq] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  symm
  rw [Finset.prod_val]
  exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors
    ((Finset.mem_powerset.mp hS) hp)

/-- Multiplicativity identifies the divisor main sum with the block main sum.
Derived bridge between BJS p. 4 equation 3 and the lab block representation. -/
theorem mainSum_primeFactors_eq_block_main (s : BoundingSieve) (c : Finset ℕ → ℝ) :
    s.mainSum (fun d => c d.primeFactors) = wMain s.prodPrimes.primeFactors c s.nu := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, c d.primeFactors *
        ∏ p ∈ d.primeFactors, s.nu p := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [s.prod_primeFactors_nu (Nat.mem_divisors.mp hd).1]
    _ = _ := by
      simpa only [wMain] using sum_divisors_primeFactors_eq_powerset s
        (fun S => c S * ∏ p ∈ S, s.nu p)

end LeanLab.AlmostPrimeSums.Decomp1527b
