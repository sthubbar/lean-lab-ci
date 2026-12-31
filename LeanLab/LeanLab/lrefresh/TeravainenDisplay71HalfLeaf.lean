import LeanLab.Teravainen2016.Prop51Split1122b
import LeanLab.Teravainen2016.SingularLower1122d

/-!
Leaf file for the honest reopen of `leaf_display71_half_normalized_display` in `LeanLab/LeanLab/Teravainen2016/SPLIT_display71_half.lean`.
The proof that branch claude/lrefresh-honest-reopen-circular-1231 removed rested on the
unproved parent `display71_half`; the statement is restored as an open LEAF here and
the existing theorem delegates to this leaf.
-/

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: the normalized form of display (7.1) on the half range `N/3 < n < N/2` for small
`ε ≤ 1`. The singular product is replaced by its main factor
`(W / φ(W))^(3/2) * Q / #QRes`, and the range is required to satisfy `3 Q ≤ N`. This is the
weighted prime lower bound on the half interval in its normalized form, obtained from Theorem 6.5
and Hypothesis 6.4 once the adapted frequencies of Lemma 7.1 are supplied. -/
theorem leaf_display71_half_normalized_display_leaf :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
        3 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          δ₁ * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
              ((Q : ℝ) / #(QRes Q (WW J w) b)) *
              (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  sorry

end LeanLab.Teravainen2016
