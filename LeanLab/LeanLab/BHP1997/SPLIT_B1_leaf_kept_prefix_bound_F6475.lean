/- Job B1 unit 11: proof of leaf_kept_prefix_bound_F6475. AI wrote the Lean code. -/
/-
The target statement is false: the target file already proves
`leaf_kept_prefix_bound_F6475_false`, a counterexample profile that is constant in
the index and leaves a full window prefix error equal to the scale. This file records
the negation of the universally closed target statement. It imports the target file,
so it gives no wiring. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompF6475

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- The closed form of `leaf_kept_prefix_bound_F6475` is false. -/
theorem leaf_kept_prefix_bound_F6475_b1_false :
    ¬ (∀ {ε : ℝ} (_hε : 0 < ε) (_hε8 : ε ≤ 1 / 10 ^ 8)
      (D : ℝ → ℕ → ℝ) (K : ℝ)
      (_hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro h
  have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  exact leaf_kept_prefix_bound_F6475_false hε (fun D K hLip => h hε le_rfl D K hLip)

end LeanLab.BHP1997.DecompC165d
