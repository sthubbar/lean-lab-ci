/-
P0069 page 7 display 2.5.
The principal model for the long polynomial and its replacement error.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp561m

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

/-- P0069 page 7 display 2.5, replace only the long polynomial by its principal model.
The short polynomial still has its actual coefficients and rational phase. -/
noncomputable def longPrincipal561 (ε D x : ℝ) (b : ℕ → ℂ) (u : ℝ) (N : ℕ) : ℂ :=
  u / Real.log x *
    ∑ q ∈ Finset.Icc 1 ⌊Real.log x ^ (2 * D)⌋₊,
      (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) *
        ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q),
          ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
            (Real.log x ^ (4 * D) / (q * length512 ε x)),
            polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) (fun _ => 1) t *
            polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b ((r : ℝ) / q + t) *
            @fourier 1 (-(N : ℤ)) ((((r : ℝ) / q + t) : ℝ) : AddCircle (1 : ℝ))

/-- P0069 page 7 display 2.5, the long coefficient replacement error alone. -/
noncomputable def longReplacementError561 (ε D x : ℝ) (a b : ℕ → ℂ) (u : ℝ) : ℝ :=
  ∑ N ∈ frequencies512 ε x,
    ‖(∫ t in major512 ε D x, integrand512 ε x a b N t) - longPrincipal561 ε D x b u N‖ ^ 2

end LeanLab.BHP1997.Decomp561n
