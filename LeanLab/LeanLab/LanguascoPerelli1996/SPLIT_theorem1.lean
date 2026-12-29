import LeanLab.LanguascoPerelli1996.Statements

namespace LeanLab.LanguascoPerelli1996
open Real Filter Topology ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-- LEAF. The real coordinate of the pair-correlation error is bounded by
the relative error scale. This is the real-part step before the complex norm
is assembled. -/
theorem leaf_theorem1_real_error :
    GRH → ∀ A : ℝ, 1 < A → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ,
      X * Real.log X ≤ T → T ≤ X ^ A → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X / Real.log X ^ 4 →
      ∀ a : ℕ, Nat.Coprime a q →
        |(F X T q a - ((1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X : ℝ) : ℂ)).re| ≤
          η * (1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X) := by
  sorry

/-- LEAF. The imaginary coordinate of the pair-correlation error is bounded
by the relative error scale. This is the imaginary-part step before the
complex norm is assembled. -/
theorem leaf_theorem1_imag_error :
    GRH → ∀ A : ℝ, 1 < A → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ,
      X * Real.log X ≤ T → T ≤ X ^ A → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X / Real.log X ^ 4 →
      ∀ a : ℕ, Nat.Coprime a q →
        |(F X T q a - ((1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X : ℝ) : ℂ)).im| ≤
          η * (1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X) := by
  sorry

/-- Assembly of the complex norm from the two coordinate error estimates. -/
theorem theorem1_split : Theorem1 := by
  intro hG A hA η hη
  obtain ⟨X0r, hr⟩ := leaf_theorem1_real_error hG A hA (η / 2) (by linarith)
  obtain ⟨X0i, hi⟩ := leaf_theorem1_imag_error hG A hA (η / 2) (by linarith)
  refine ⟨max X0r X0i, ?_⟩
  intro X hX T hTlower hTupper q inst hq a ha
  have hXr : X0r ≤ X := (le_max_left _ _).trans hX
  have hXi : X0i ≤ X := (le_max_right _ _).trans hX
  have hr' := hr X hXr T hTlower hTupper q hq a ha
  have hi' := hi X hXi T hTlower hTupper q hq a ha
  calc
    ‖F X T q a - ((1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X : ℝ) : ℂ)‖ ≤
        |(F X T q a - ((1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X : ℝ) : ℂ)).re| +
          |(F X T q a - ((1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X : ℝ) : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (η / 2) * (1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X) +
          (η / 2) * (1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X) :=
      add_le_add hr' hi'
    _ = η * (1 / π * (Nat.totient q : ℝ) ^ 2 * T * Real.log X) := by ring

end LeanLab.LanguascoPerelli1996
