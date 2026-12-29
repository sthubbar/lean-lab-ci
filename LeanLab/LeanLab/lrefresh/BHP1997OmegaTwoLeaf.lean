import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_squarefree_cofactor

/-!
Leaf file for the honest reopen of `upper_self_scaled_deleted_squarefree_cofactor_omega_two_bound`
in `LeanLab/LeanLab/BHP1997/SPLIT_upper_self_scaled_deleted_composite_cofactor_omega.lean`.

The existing file proved that statement by `exfalso` from the refuted leaf
`upper_self_scaled_principal_trivial_character`, so the statement is restored as an open LEAF here
and the existing theorem delegates to this leaf. The k = 2 term `upperBuchstabTerm 2` is written
in its unfolded form because the definition `upperBuchstabTerm` lives in the existing file, which
imports this leaf file.
-/

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF: Baker Harman Pintz 1997, Section 5 page 53, the deleted density on the cofactors
n4 with exactly 2 prime factors counted with multiplicity, the k = 2 term of the Buchstab sum.
The statement is LEAF k = 2 of
`SPLIT_upper_self_scaled_deleted_composite_cofactor_omega`, with `upperBuchstabTerm 2` written
unfolded as `if 2 ≤ u then (1 / u) * ∫ t in 1..(u - 1), (if 1 ≤ t then 1 / t else 0) else 0`. -/
theorem upper_self_scaled_deleted_squarefree_cofactor_omega_two_bound_leaf
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else (if ((0 : ℕ) : ℝ) + 2 ≤ ((1 - a - b - c) / c) then
                        (1 / ((1 - a - b - c) / c)) *
                          ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
                            (if (1 : ℝ) ≤ t then 1 / t else 0)
                      else 0) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

end LeanLab.BHP1997.Upper312Route
