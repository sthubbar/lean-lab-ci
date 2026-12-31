import LeanLab.Cai2002.SPLIT_leaf_split118_wu_small

/-!
Leaf file for the honest reopen of `leaf_split118_wu_small_low_lower_wu1993` in `LeanLab/LeanLab/Cai2002/SPLIT_leaf_split118_wu_small_low_cited.lean`.
The proof that branch claude/lrefresh-honest-reopen-circular-1231 removed rested on the
unproved parent `leaf_split118_wu_small_low`; the statement is restored as an open LEAF here and
the existing theorem delegates to this leaf.
-/

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993, Theoreme 2, display 1.7, page 111: the bounded-g mean value
estimate for short interval primes in progressions, restricted to the moduli q
at most one eighth of Q = floor(x^(theta - 1/2) / log x^(A + 10)), with every
g n bounded by one. -/
theorem leaf_split118_wu_small_low_lower_wu1993_leaf (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 8),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

end LeanLab.Cai2002
