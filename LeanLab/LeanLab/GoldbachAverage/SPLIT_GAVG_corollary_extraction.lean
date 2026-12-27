import LeanLab.GoldbachAverage.DecompJ202

/-!
OPUS-GAVG. Proof of `LeanLab.GoldbachAverage.DecompJ202.corollary_extraction` with the same
statement, CONDITIONAL ON its own hypothesis `GranvilleTheorem3`, which the statement takes as
an argument. For each k take the set from Theorem 3 at epsilon k, then a cutoff past the point
where g exceeds twice its constant and past k plus one.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.SPLIT_GAVG_corollary_extraction
open Classical Filter Set
open Decomp124 State124 Decomp124b

theorem corollary_extraction (g : ℝ → ℝ) (hg : Tendsto g atTop atTop)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (nhds 0))
    (h_th3 : GranvilleTheorem3) :
    ∃ (X : ℕ → ℝ) (P_seq : ℕ → Set ℕ),
      (∀ k, 0 < X k) ∧ (Tendsto X atTop atTop) ∧
      (∀ k, ∀ p ∈ P_seq k, Nat.Prime p) ∧
      (∀ k, ∀ᶠ x : ℝ in atTop, (count (P_seq k) x : ℝ) ≤ (g (X k) / 2) * Real.sqrt x) ∧
      (∀ k, ∀ᶠ x : ℝ in atTop, (badEven (P_seq k) x : ℝ) ≤ ε k * x) := by
  choose κ P hκ hP hev using fun k => h_th3 (ε k) (hε k)
  have hM : ∀ k, ∃ M : ℝ, ∀ y ≥ M, 2 * κ k ≤ g y := fun k =>
    Filter.eventually_atTop.mp (tendsto_atTop.mp hg (2 * κ k))
  choose M hM using hM
  refine ⟨fun k => max (M k) ((k : ℝ) + 1), P, ?_, ?_, hP, ?_, ?_⟩
  · intro k
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  · exact tendsto_atTop_mono (fun k => le_max_right _ _)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  · intro k
    filter_upwards [hev k] with x hx
    have hg' := hM k _ (le_max_left (M k) ((k : ℝ) + 1))
    exact hx.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · intro k
    filter_upwards [hev k] with x hx
    exact hx.2

/-- The statement is the target's own: the two constants have the same type. -/
example : @DecompJ202.corollary_extraction = @corollary_extraction := rfl

end LeanLab.GoldbachAverage.SPLIT_GAVG_corollary_extraction

#print axioms LeanLab.GoldbachAverage.SPLIT_GAVG_corollary_extraction.corollary_extraction
