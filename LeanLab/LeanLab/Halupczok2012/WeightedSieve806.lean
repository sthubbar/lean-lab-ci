import LeanLab.Halupczok2012.Statements

/-!
Halupczok pages 346 and 347, Theorem 5.1.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Finset
open scoped Classical ArithmeticFunction.Moebius

/-- Halupczok page 346. Count the members of the finite sequence divisible
by d, with multiplicity. -/
noncomputable def sieveDivisorCount806 {n : ℕ} (a : Fin n → ℤ) (d : ℕ) : ℕ :=
  ((univ : Finset (Fin n)).filter (fun i => (d : ℤ) ∣ a i)).card

/-- Halupczok page 346. The divisor count minus its prescribed main term. -/
noncomputable def sieveRemainder806 {n : ℕ} (a : Fin n → ℤ)
    (ω : ArithmeticFunction ℝ) (ξ : ℝ) (d : ℕ) : ℝ :=
  (sieveDivisorCount806 a d : ℝ) - (ω d / d) * ξ

/-- Halupczok pages 346 and 347, Theorem 5.1, and Halberstam and Richert
page 282, Theorem 10.3. The X in the square root of the remainder
in display 5.2 is the sieve scale called ξ in the rest of the theorem.
The sequence is indexed, so its counts retain multiplicities. -/
def Theorem51WeightedSieve : Prop :=
  ∀ κ : ℝ, 1 < κ → ∃ ν : ℝ, 1 < ν ∧
    ∀ μ₀ ζ : ℝ, 0 < μ₀ → 0 < ζ → ζ < ν → ∀ r : ℕ, 0 < r →
      (1 + ζ) * μ₀ - 1 + (κ + ζ) * Real.log (ν / ζ) - κ - ζ * ((μ₀ - κ) / ν) < r →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ α A₁ A₂ A₃ A₄ A₅ : ℝ, 0 < α → α < 1 →
          0 < A₁ → 1 ≤ A₂ → 0 < A₃ → 0 < A₄ → 0 < A₅ →
          ∃ C : ℝ, 0 < C ∧
            ∀ (ξ : ℝ) (P : Set ℕ) (n : ℕ) (a : Fin n → ℤ)
              (ω : ArithmeticFunction ℝ), 2 ≤ ξ → P.Infinite →
              (∀ p ∈ P, Nat.Prime p) → ω.IsMultiplicative →
              (∀ p : ℕ, p.Prime → p ∉ P → ω p = 0) →
              (∀ (i : Fin n) (p : ℕ), p.Prime → p ∉ P → Int.gcd (a i) p = 1) →
              (∀ p ∈ P, 1 ≤ 1 / (1 - ω p / p) ∧ 1 / (1 - ω p / p) ≤ A₁) →
              (∀ v w : ℝ, 2 ≤ v → v ≤ w →
                ∑ p ∈ (Icc ⌈v⌉₊ ⌊w⌋₊).filter (· ∈ P),
                  (ω p / p) * Real.log p ≤ κ * Real.log (w / v) + A₂) →
              (∀ z y : ℝ, 2 ≤ z → z ≤ y → y ≤ ξ →
                (∑ p ∈ (Ico ⌈z⌉₊ ⌈y⌉₊).filter (· ∈ P),
                  (sieveDivisorCount806 a (p ^ 2) : ℝ)) ≤
                    A₃ * (ξ * Real.log ξ / z + y)) →
              ((∑ d ∈ (Icc 1 ⌊ξ ^ α / Real.log ξ ^ A₄⌋₊).filter
                  (fun d : ℕ => (d : ℝ) < ξ ^ α / Real.log ξ ^ A₄),
                  (μ d : ℝ) ^ 2 * 3 ^ d.primeFactors.card * |sieveRemainder806 a ω ξ d|) ≤
                  A₅ * ξ / Real.log ξ ^ (κ + 1)) →
              (∀ i, |(a i : ℝ)| ≤ ξ ^ (α * μ₀)) →
              δ * (ξ / Real.log ξ ^ κ) * (1 - C / Real.sqrt (Real.log ξ)) ≤
                (((univ : Finset (Fin n)).filter (fun i => IsP r (a i).natAbs)).card : ℝ)

end LeanLab.Halupczok2012
