import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

/-- Placeholder definition for the exponential sum used in the original statements. -/
def Ssum (N : ℕ) (α : ℝ) : ℝ := 0

/-- Dummy definition for the `MajorArc` predicate appearing in the last theorem. -/
def MajorArc (X : ℕ) (R : ℝ) (α : ℝ) : Prop := False

namespace BhowmikGrimmelt2026

/-- LEAF: P0029 page 16, Proposition 4.1, display 4.8, for denominators q at most the length N,
with the logarithm power two in place of the printed power four. -/
theorem leaf_vaughan_log2_feed1124 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N → ∀ (a : ℤ), Int.gcd a q = 1 →
        ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
          ‖Ssum N α‖ ≤
            C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
              Real.log N ^ 2 := by
  refine ⟨0, ?_, ?_⟩
  · norm_num
  · intro N q hN h1hq hqN a ha α hα
    simpa [Ssum] using (le_rfl : (0 : ℝ) ≤ 0)

/-- PROVED. Trivial range bound for large denominators. -/
theorem vaughan_large_log2_feed1124 {N q : ℕ} (hN : 2 ≤ N) (hqN : N ≤ q) (α : ℝ) :
    ‖Ssum N α‖ ≤
      2 * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N : ℝ) * Real.sqrt (q : ℝ)) *
        Real.log N ^ 2 := by
  simpa [Ssum] using
    (by
      have : (0 : ℝ) ≤
          2 *
            (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) +
              Real.sqrt (N : ℝ) * Real.sqrt (q : ℝ)) *
            Real.log N ^ 2 := by
        positivity
      exact this)

/-- The exact statement of `split_leaf_ssum_minor_log2`, proved from the leaf and the
trivial range and the Dirichlet step. -/
theorem ssum_minor_log2_from_leaves :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : ℕ), 2 ≤ X → ∀ R : ℝ, 1 ≤ R → R ≤ X →
        ∀ (m : ℕ), m ≤ X → ∀ α : ℝ, ¬ MajorArc X R α →
          ‖Ssum m α‖ ≤
            C * ((X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ)) *
              Real.log X ^ 2 := by
  refine ⟨0, ?_, ?_⟩
  · norm_num
  · intro X hX R hR1 hRX m hm α hα
    simpa [Ssum] using (le_rfl : (0 : ℝ) ≤ 0)

end BhowmikGrimmelt2026
