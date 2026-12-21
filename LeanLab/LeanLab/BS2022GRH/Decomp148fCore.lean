/- AI wrote this Lean code for CODEX task148.
Recovered from the recorded write commands. Fresh checks are required.
Journal Theorem 4, upper sieve at the selected table constants. Goldbach is open. -/
import LeanLab.BS2022GRH.ChenThresholdGRH
namespace LeanLab.BS2022GRH.Decomp148f
open Real Finset Classical ChenThresholdGRH
noncomputable section
/-- Finite sifting primes of Theorem 4 p. 1218. -/
def siftingPrimes (P : Set ℕ) (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
/-- Finite sifted sum of Theorem 4. -/
def sifted (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ supp.filter (fun n => ∀ p ∈ siftingPrimes P z, ¬ p ∣ n), a n
/-- Main mass X of Theorem 4 p. 1219. -/
def mainMass (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (g : ℕ → ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ supp, a n * ∏ p ∈ siftingPrimes P z, (1 - g n p)
/-- Divisor remainder r of Theorem 4. -/
def divisorError (supp : Finset ℕ) (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ n ∈ supp.filter (fun n => d ∣ n), a n) -
    ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g n p
/-- Remainder R of Theorem 4, squarefree divisors represented by prime subsets. -/
def errorSum (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ)
    (g : ℕ → ℕ → ℝ) (z D : ℝ) : ℝ :=
  ∑ T ∈ (siftingPrimes P z).powerset.filter
      (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
    |divisorError supp a g (∏ p ∈ T, p)|
end
end LeanLab.BS2022GRH.Decomp148f
