/-
P0069 Baker Harman Pintz 1997, Section 5, pages 43 to 53. A split of the OPEN leaf
`upslack_nonprincipal_prefix` of Prep1121UpslackRoute that follows the paper's route
for the non-principal character estimate: partial summation against the slowly varying
factor `v / D` reduces to the twisted prefix sums of the raw weight b1, which are
`O(Y L^{-A})` by the Siegel-Walfisz theorem applied to g, h, j and the kept part of k.
The paper leaves this implicit in "from the prime number theorem". HARD.
New file, no new definition, the sealed statement is untouched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The reciprocal factor `v / D x m` has bounded variation on the interval
`rightInterval ε x` because `D x m` is bounded below by `c > 0` and has Lipschitz
variation at most `K * |m - m'| / x^(11/20 + ε)`. The variation of `v / D` is at most
`|v| * K / c^2 * |m - m'| / x^(11/20 + ε)`. This is a simple calculus estimate. -/
theorem LEAF_invDLip
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∃ K' : ℝ, ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(v : ℝ) / D x m - (v : ℝ) / D x m'| ≤ K' * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF: The character sum of the raw weight b1 against a non-principal character
χ modulo q (with q ≤ log^A x) over the interval `rightInterval ε x` filtered by `m ≤ t`
is bounded by `C * x^(11/20 + ε) * log x^(-A)` for any A > 0. This is the Siegel-Walfisz
estimate for the products of primes in g, h, j and the kept part of k, as stated on
page 53 "from the prime number theorem". -/
theorem LEAF_rawCharSumBound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Partial summation transfers the raw character sum bound to the normalized
coefficient `v / D x m`. If the raw weight b1 has character sum bounded by
`C * Y * log x^(-A)` and the factor `v / D` has variation bounded by
`K' * |m - m'| / Y`, then the sum with factor `v / D` is bounded by
`C' * Y * log x^(-A)` with `C'` depending on `C`, `K'`, and `|v|/c`. -/
theorem LEAF_partialSumTransfer
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A) :
    (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    → (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  sorry

/-- Assembly: The non-principal prefix estimate for the normalized coefficient
`v / D x m`. This is the exact statement of `upslack_nonprincipal_prefix` from
Prep1121UpslackRoute, proved from the three leaves above with no sorry. -/
theorem upslack_nonprincipal_prefix_F8478
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have h₁ : ∃ K' : ℝ, ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(v : ℝ) / D x m - (v : ℝ) / D x m'| ≤ K' * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
    apply LEAF_invDLip hε hε8 v hc hDc hDLip
  have h₂ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply LEAF_rawCharSumBound hε hε8 hA
  have h₃ : (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    → (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    apply LEAF_partialSumTransfer hε hε8 v hc hDc hDLip hA
  have h₄ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    exact h₃ h₂
  exact h₄

end LeanLab.BHP1997.DecompC165d