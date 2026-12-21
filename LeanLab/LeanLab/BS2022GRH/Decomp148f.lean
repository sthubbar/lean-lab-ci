/- AI wrote this Lean code for CODEX task148.
Recovered from the recorded write commands. Fresh checks are required.
Journal Theorem 4, upper sieve at the selected table constants. Goldbach is open. -/
import LeanLab.BS2022GRH.Decomp374e
namespace LeanLab.BS2022GRH.Decomp148f
open Real Finset Classical ChenThresholdGRH
noncomputable section
/-- Upper half of Theorem 4 p. 1218 on 1 ≤ s ≤ 3.
The existing Rosser assembly supplies the row with constants 112 and 114. -/
theorem upper_sieve (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ)
    (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hsupp : ∀ n, n ∉ supp → a n = 0)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hzD : z ≤ D) (hs : log D / log z ≤ 3) :
    sifted supp a P z ≤
      (2 * exp eulerMascheroniConstant / (log D / log z) +
        (1 / 8349 : ℝ) * 112 * exp 2 * hS (log D / log z)) * mainMass supp a P g z +
      errorSum supp a P Q g z D := by
  exact Decomp374e.upper_sieve supp a P Q g z D ha hsupp hP hQ hg hz hprod hzD hs
end
end LeanLab.BS2022GRH.Decomp148f
#print axioms LeanLab.BS2022GRH.Decomp148f.upper_sieve
