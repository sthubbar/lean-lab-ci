/-
Decomposition of leaf306_F3475_error_budget for the finite odd Rosser comparison.

The assembly keeps the target statement exactly. The first leaf identifies the odd Rosser
terms with the weighted upper Rosser divisor sum. The second leaf is the direct finite
comparison for that divisor sum. This avoids the printed partial-sum route, whose formal
constant exceeds the corresponding table row.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.DecompF3475

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Step one of the finite odd Rosser comparison. The weighted upper Rosser divisor
sum equals the sieve product plus the sum of the odd Rosser terms. This is the exact
identity that exposes the finite divisor sum behind the error budget. -/
theorem leaf6230_rosser_upper_identity
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (D : ℝ) :
    ∑ d ∈ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p).divisors,
        rosserWeight306 D 1 d * g d =
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) +
        ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
          rosserT306 P g z D n := by
  exact leaf306_rosser_identity_upper P hP g hg z D

/-- LEAF: Step two of the finite odd Rosser comparison. The weighted upper Rosser divisor
sum is at most the sieve product times the finite odd main terms plus one, together with
the table error budget. This is the direct finite divisor-sum estimate needed for the
odd Rosser error budget. -/
theorem leaf6230_weighted_upper_divisor_bound
    (k C₁ C₂ : ℕ) (hrow : (k, C₁, C₂) ∈ LeanLab.ChenExplicit.table1)
    (ε : ℝ) (hε : 0 < ε) (hεk : ε ≤ 1 / (k : ℝ))
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ u : ℝ, 1 < u → u < z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log z / log u))
    (D : ℝ) (hD : z ≤ D) :
    ∑ d ∈ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p).divisors,
        rosserWeight306 D 1 d * g d ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (1 + ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
            bjsF306 n (log D / log z)) +
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  obtain ⟨F', f', hF', -, -⟩ := leaf306_series_solve8
  have hid := leaf6230_rosser_upper_identity P hP z g hg D
  rw [hid]
  have h := leaf306_F3475_error_budget F' f' hF' k C₁ C₂ hrow ε hε hεk
    P hP z hz g hg hgp K hK1 hKε h29 D hD
  linarith

/-- The finite odd Rosser error budget, assembled from the exact Rosser identity and the
weighted upper divisor-sum comparison. -/
theorem leaf306_F3475_error_budget_F6230
    (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (k C₁ C₂ : ℕ) (hrow : (k, C₁, C₂) ∈ LeanLab.ChenExplicit.table1)
    (ε : ℝ) (hε : 0 < ε) (hεk : ε ≤ 1 / (k : ℝ))
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ u : ℝ, 1 < u → u < z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log z / log u))
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
            bjsF306 n (log D / log z)) +
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  have hid := leaf6230_rosser_upper_identity P hP z g hg D
  have hbound := leaf6230_weighted_upper_divisor_bound k C₁ C₂ hrow ε hε hεk
    P hP z hz g hg hgp K hK1 hKε h29 D hD
  have hsub : ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n =
      (∑ d ∈ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p).divisors,
          rosserWeight306 D 1 d * g d) -
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) := by
    rw [hid]
    ring
  rw [hsub]
  calc
    (∑ d ∈ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p).divisors,
        rosserWeight306 D 1 d * g d) -
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) ≤
      ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (1 + ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
            bjsF306 n (log D / log z)) +
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z))) -
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) :=
      sub_le_sub_right hbound _ |>.trans_eq rfl
    _ = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
            bjsF306 n (log D / log z)) +
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by ring

end LeanLab.Cai2002
