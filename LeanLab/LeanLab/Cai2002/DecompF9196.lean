/-
Split of the even grid certificate for BJS Lemma 7.

The assembly uses the minimal recursive table. At level one it takes the nonnegative
envelope of the initial quotient. At every later level it takes the nonnegative envelope
of the required Riemann sum. The only numerical obligation left open is the comparison
of this table with the even sieve envelope.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split1122bGridCert

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The minimal nonnegative recursive grid table used in the assembly. -/
noncomputable def gridTableF9196 : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | 1 => fun k => max 0 ((3 - (k : ℝ) / 10000) / ((k : ℝ) / 10000))
  | (n + 2) => fun k => max 0
      ((∑ i ∈ range (10000 * (n + 2 + 3)),
        gridTableF9196 (n + 1)
          ((if Odd (n + 2) then max k 30000 else k) + i - 10000)) / (k : ℝ))

/-- LEAF Nonnegativity step. Every value of the recursively defined grid table is
nonnegative. This is the zero lower bound needed by all four certificate components. -/
theorem leaf9196_grid_nonneg : ∀ n k, 0 ≤ gridTableF9196 n k := by
  sorry

/-- LEAF Initial grid step. On the interval from one to three, the initial quotient is
at most the first level of the recursive grid table. -/
theorem leaf9196_grid_base :
    ∀ k : ℕ, 10000 ≤ k → k ≤ 30000 →
      (3 - (k : ℝ) / 10000) / ((k : ℝ) / 10000) ≤ gridTableF9196 1 k := by
  sorry

/-- LEAF Recursive grid step. For every admissible level and grid point, the shifted
Riemann sum divided by the grid coordinate is at most the next table value. -/
theorem leaf9196_grid_step :
    ∀ n, 2 ≤ n → n ≤ 500 → ∀ k : ℕ,
      ((Odd n ∧ 10000 ≤ k) ∨ (Even n ∧ 20000 ≤ k)) →
      k < 10000 * (n + 2) →
      (∑ i ∈ range (10000 * (n + 3)),
        gridTableF9196 (n - 1)
          ((if Odd n then max k 30000 else k) + i - 10000)) / (k : ℝ) ≤
        gridTableF9196 n k := by
  sorry

/-- LEAF Even envelope step. At every even level from four through five hundred, the
minimal recursive table at ten times an admissible grid index is bounded above by the
corresponding power of the sieve constant times the shifted sieve envelope. -/
theorem leaf9196_grid_even_bound :
    ∀ n, 4 ≤ n → n ≤ 500 → Even n → ∀ j : ℕ, 2000 ≤ j → j < 1000 * (n + 2) →
      gridTableF9196 n (10 * j) ≤
        2 * exp 2 * bjsC306 n ^ (n - 1) *
          LeanLab.ChenExplicit.hSieve (((j : ℝ) + 1) / 1000) := by
  sorry

/-- The even grid certificate assembled from the four LEAF steps. -/
theorem lemma7_grid_cert_even1122e_F9196 : ∃ U : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ U n k) ∧ (∀ k : ℕ, 10000 ≤ k → k ≤ 30000 → (3 - (k : ℝ) / 10000) / ((k : ℝ) / 10000) ≤ U 1 k) ∧ (∀ n, 2 ≤ n → n ≤ 500 → ∀ k : ℕ, ((Odd n ∧ 10000 ≤ k) ∨ (Even n ∧ 20000 ≤ k)) → k < 10000 * (n + 2) → (∑ i ∈ range (10000 * (n + 3)), U (n - 1) ((if Odd n then max k 30000 else k) + i - 10000)) / (k : ℝ) ≤ U n k) ∧ (∀ n, 4 ≤ n → n ≤ 500 → Even n → ∀ j : ℕ, 2000 ≤ j → j < 1000 * (n + 2) → U n (10 * j) ≤ 2 * exp 2 * bjsC306 n ^ (n - 1) * LeanLab.ChenExplicit.hSieve (((j : ℝ) + 1) / 1000)) := by
  exact ⟨gridTableF9196, leaf9196_grid_nonneg, leaf9196_grid_base,
    leaf9196_grid_step, leaf9196_grid_even_bound⟩

#eval decide (Even 4 ∧ 4 ≤ 500 ∧ 2000 ≤ 2000 ∧ 2000 < 1000 * (4 + 2))

end LeanLab.Cai2002
