/-
The Proposition 8.1 exceptional zero hypothesis under a real zero exclusion.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring

namespace LeanLab.BhowmikGrimmelt2026

/-- CONDITIONAL ON nonvanishing at real arguments strictly between one half and one. A zero satisfying the fixed
width in the two count leaves confines the scale below three. Thus either
filtered count admits the constant three at every nonnegative exponent.
The exceptional zero range comes from the setup on P0029 page 30. -/
theorem count_dyadic_of_real_nonvanishing902
    (hZ : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (β : ℝ),
      1 / 2 < β → β < 1 → ψ.LFunction (β : ℂ) ≠ 0)
    {X a : ℝ} (hX : 2 ≤ X) (ha : 0 ≤ a)
    (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ)
    (hδ : 0 < δ) (hclose : δ < (1 / 2) / Real.log X)
    (hzero : χ.LFunction ((1 - δ : ℝ) : ℂ) = 0)
    (p : ℕ → Prop) [DecidablePred p] :
    (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).filter p).card : ℝ) ≤ 3 * X ^ a := by
  have hXlt : X < 3 := by
    by_contra! hlarge
    have hlog : 1 ≤ Real.log X := by
      rw [← Real.log_exp (1 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _)
        (Real.exp_one_lt_three.le.trans hlarge)
    have hδlt : δ < 1 / 2 := hclose.trans_le
      (div_le_self (by norm_num) hlog)
    exact hZ r χ (1 - δ) (by linarith) (by linarith) hzero
  have hinterval : (Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
    rw [Nat.card_Icc]
    have hceil : 1 ≤ ⌈X / 2⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega
  calc
    (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).filter p).card : ℝ) ≤ (⌊X⌋₊ : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hinterval)
    _ ≤ X := Nat.floor_le (by linarith)
    _ ≤ 3 := hXlt.le
    _ ≤ 3 * X ^ a := le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow (by linarith) ha)

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.count_dyadic_of_real_nonvanishing902
