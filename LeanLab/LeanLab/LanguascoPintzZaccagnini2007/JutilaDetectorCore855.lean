import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_theorem18_1129

/-!
Weights and parameters for the detector in Jutila pages 45 to 54.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 page 45, display 1.2, with `f(n) = μ(n) φ(n)` as on page 50, Lemma-6: the Selberg
pseudocharacter `ψ_r(n) = μ((r, n)) φ((r, n))`. -/
def jutPsi1129 (r n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius (Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ)

/-- Jutila 1977 page 49, displays 2.5 and 2.6, the Barban and Vehov weights: `λ_d = μ(d)` for
`d < z₁`, `λ_d = μ(d) log (z₂ / d) / log (z₂ / z₁)` for `z₁ ≤ d ≤ z₂`, and `0` for `d > z₂`. -/
def jutLam1129 (z₁ z₂ : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) < z₁ then (ArithmeticFunction.moebius d : ℝ)
  else if (d : ℝ) ≤ z₂ then
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (z₂ / d) / Real.log (z₂ / z₁))
  else 0

/-- Jutila 1977 page 50, Lemma-6: `a(n) = ∑_{d ∣ n} λ_d`. -/
def jutA1129 (z₁ z₂ : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, jutLam1129 z₁ z₂ d

/-- Jutila 1977 page 54, the weight `C(m, χ_j) = ∑_{r ≤ R, (r, q_j) = 1} μ²(r) ψ_r(m) r⁻¹`, which
depends only on the modulus `q` of the character. It is the inner sum over `r` of display 2.9. -/
def jutC1129 (R : ℝ) (q m : ℕ) : ℝ :=
  ∑ r ∈ (Finset.range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q),
    (ArithmeticFunction.moebius r : ℝ) ^ 2 * jutPsi1129 r m / r

/-- Jutila 1977 page 52, the display before 3.2: `R = D^ε`. -/
def jutR1129 (ε D : ℝ) : ℝ := D ^ ε

/-- Jutila 1977 page 52, the display before 3.2: `z₁ = D^(1/2 + 7ε)`. -/
def jutZ1_1129 (ε D : ℝ) : ℝ := D ^ (1 / 2 + 7 * ε)

/-- Jutila 1977 page 52, the display before 3.2: `z₂ = D^(1/2 + 8ε)`. -/
def jutZ2_1129 (ε D : ℝ) : ℝ := D ^ (1 / 2 + 8 * ε)

/-- Jutila 1977 page 52, the display before 3.2: `X = D^(1 + 12ε)`. -/
def jutX1129 (ε D : ℝ) : ℝ := D ^ (1 + 12 * ε)

/-- Jutila 1977 page 50, Lemma-6, the line before display 2.9: `x = X log² D`. -/
def jutx1129 (ε D : ℝ) : ℝ := jutX1129 ε D * Real.log D ^ 2

/-- Jutila 1977 page 50, display 2.9: the range `z₁ < n ≤ x` of the Dirichlet polynomial. -/
def jutIdx1129 (ε D : ℝ) : Finset ℕ := Finset.Ioc ⌊jutZ1_1129 ε D⌋₊ ⌊jutx1129 ε D⌋₊

/-- Jutila 1977 page 50, display 2.9, in the form of page 54:
`g(ρ, χ) = ∑_{z₁ < n ≤ x} a(n) χ(n) e^(-n/X) n^(-ρ) C(n, χ)`, at the zero `ρ` of `L(s, χ)` carried
by the triple `z`. -/
def jutG1129 (ε D : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) : ℂ :=
  ∑ n ∈ jutIdx1129 ε D,
    ((jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n * Real.exp (-(n / jutX1129 ε D)) : ℝ) : ℂ) *
      ((jutC1129 (jutR1129 ε D) z.1 n : ℝ) : ℂ) * z.2.1 (n : ZMod z.1) * (n : ℂ) ^ (-z.2.2)

/-- Jutila 1977 page 52, the line after display 3.2: the coefficient `a_n` of
`f(s, χ) = g(s + α, χ)` in display 3.7, namely `a(n) e^(-n/X) n^(-α)`. -/
def jutAco1129 (ε D α : ℝ) (n : ℕ) : ℝ :=
  jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n * Real.exp (-(n / jutX1129 ε D)) *
    (n : ℝ) ^ (-α)

end

end LeanLab.LPZ2007
