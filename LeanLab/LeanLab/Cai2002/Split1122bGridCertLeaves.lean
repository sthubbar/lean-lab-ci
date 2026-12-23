/-
LEAF file for the even grid certificate of BJS Lemma 7, Bordignon, Johnston and Starichkova,
arXiv 2207.09452v6, papers/P0009.pdf, Section 2.2, last paragraph, page 8, with displays 15,
16, 17 and 21 and c_n of Table 2. Branch repair omos/fix-free-gq-2-task11572 moved the open
numerical table step out of Split1122bGridCert.lean into the LEAF declaration below, and the
parent file proves lemma7_grid_cert_even1122e from it. The Riemann step here is 1 / 10000 in
place of the paper's 1 / 1000, see notes/burst-20261124/Cai2002-S9-12-grid-cert.md.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306Theorem6

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: BJS Section 2.2, last paragraph, page 8, displays 15, 16, 17 and 21: the numerical
grid certificate for even n with Riemann step 1 / 10000, a nonnegative table U on x = k / 10000
with U 1 k ≥ (3 - x) / x for 1 ≤ x ≤ 3 (display 15), the Riemann sum recursion of display 21
from display 17 for odd n and display 16 for even n, and U n (10 j) ≤ 2 e ^ 2 c_n ^ (n - 1)
h(x + 1 / 1000) at x = j / 1000 for even 4 ≤ n ≤ 500 (Table 2). Float check: ratio at least
1.002 for every even n, notes/burst-20261124/Cai2002-S9-12-scripts/grid10.py.
Class HARD: about 500 by 5000000 grid values. -/
theorem lemma7_grid_cert_even1122e_leaf : ∃ U : ℕ → ℕ → ℝ,
    (∀ n k, 0 ≤ U n k) ∧
    (∀ k : ℕ, 10000 ≤ k → k ≤ 30000 → (3 - (k : ℝ) / 10000) / ((k : ℝ) / 10000) ≤ U 1 k) ∧
    (∀ n, 2 ≤ n → n ≤ 500 → ∀ k : ℕ, ((Odd n ∧ 10000 ≤ k) ∨ (Even n ∧ 20000 ≤ k)) →
      k < 10000 * (n + 2) →
      (∑ i ∈ range (10000 * (n + 3)),
        U (n - 1) ((if Odd n then max k 30000 else k) + i - 10000)) / (k : ℝ) ≤ U n k) ∧
    (∀ n, 4 ≤ n → n ≤ 500 → Even n → ∀ j : ℕ, 2000 ≤ j → j < 1000 * (n + 2) →
      U n (10 * j) ≤ 2 * exp 2 * bjsC306 n ^ (n - 1) *
        LeanLab.ChenExplicit.hSieve (((j : ℝ) + 1) / 1000)) := by
  sorry

end LeanLab.Cai2002
