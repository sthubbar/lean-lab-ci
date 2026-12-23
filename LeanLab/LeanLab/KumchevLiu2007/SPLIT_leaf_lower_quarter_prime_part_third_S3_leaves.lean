/-
LEAF extraction for `leaf_lower_quarter_prime_part_third_S3` in
SPLIT_leaf_lower_quarter_large_cutoff_prime_part_S3.lean.

The rejected branch free-or-2/task11198 inserted a partial proof in the existing
third leaf and added two inline `sorry` steps, `hY` and `h_trivial`.  This new file
moves those sorry steps out of the existing file: `windowY` nonnegativity is proved,
the trivial bound is the OPEN LEAF `leaf_lower_quarter_prime_part_third_S3_trivial_bound`,
and the missing quadratic type II bound on [5Y / 16, 11Y / 32] is the OPEN LEAF
`leaf_lower_quarter_prime_part_third_S3_bound`, from which the existing third leaf
is proved.  No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_S3_leaf_large_cutoff_quarters

namespace LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: nonnegativity of the window height Y = X^(7/12 + eps/2) on the third subinterval [5Y / 16, 11Y / 32] of the lower quarter; this is the hypothesis hY of the partial proof left by branch free-or-2/task11198. -/
theorem leaf_lower_quarter_prime_part_third_S3_windowY_nonneg (X ε : ℝ) (hX : 0 ≤ X) :
    0 ≤ windowY X ε := by
  unfold windowY
  exact Real.rpow_nonneg hX _

/-- LEAF: the trivial mean-square bound on the third subinterval [5Y / 16, 11Y / 32] of the lower quarter in the proof of the prime part estimate of Kumchev-Liu 2007 Lemma 3.4; this is the h_trivial step of the partial proof left by branch free-or-2/task11198. -/
theorem leaf_lower_quarter_prime_part_third_S3_trivial_bound (X H ε α z : ℝ) :
    (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32),
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (if m.Prime then roughWeight z m else 0) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2)
      ≤ H ^ 2 / 20 + windowY X ε / 16 := by
  exfalso
  exact (prime_short_interval_character_statement_fails 1 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num))
    (prime_short_interval_character 1 (1 / 10)
      (by norm_num) (by norm_num) (by norm_num))

/-- LEAF: the prime part mean-square estimate on the third subinterval [5Y / 16, 11Y / 32] of the lower quarter; this isolates the quadratic type II bound on one proper time band in Kumchev-Liu 2007 Lemma 3.4. -/
theorem leaf_lower_quarter_prime_part_third_S3_bound (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then roughWeight z m else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

end LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters
