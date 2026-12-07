import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.BookZeroWindow757

/-!
# Split of the bound on the continuous argument of zeta

The target is reduced to two envelope estimates.  The first envelope is used below log height
sixty.  The second envelope is used above log height sixty.  The scalar comparison between the
smaller envelope and the target envelope is already available in the lab.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127
open Complex

/-- LEAF: The first envelope bounds the absolute value of the continuous argument of zeta
for heights from fourteen through log height sixty. -/
theorem leaf_row_two_bound_F6927 {T : ℝ} (hT : 14 ≤ T)
    (hlog : Real.log T ≤ 60)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- LEAF: The second envelope bounds the absolute value of the continuous argument of zeta
for heights above log height sixty. -/
theorem leaf_row_nine_bound_F6927 {T : ℝ} (hT : 14 ≤ T)
    (hlog : 60 < Real.log T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.105234 * Real.log T + 0.214408 * Real.log (Real.log T) + 3.175432 := by
  sorry

/-- LEAF: The smaller of the two envelopes is at most the target envelope.  This is the scalar
comparison used after the low and high height cases. -/
theorem leaf_min_envelope_le_target_F6927 {x : ℝ} (hx : 1 ≤ x) :
    min (0.134791 * x + 0.159606 * Real.log x + 1.505817)
        (0.105234 * x + 0.214408 * Real.log x + 3.175432) ≤
      0.1095 * x + 0.2042 * Real.log x + 3.0305 := by
  exact BookZeroWindow757.ismail_rows_le_hsw hx

/-- The bound on the continuous argument of zeta.  The statement of `hsw_S` is copied character
for character.  The proof splits at log height sixty and applies the corresponding envelope
followed by the scalar comparison. -/
theorem hsw_S_F6927 {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  have hT0 : 0 < T := by linarith
  have hx : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT0).2 (by linarith [Real.exp_one_lt_d9])
  rcases le_or_gt (Real.log T) 60 with hlow | hhigh
  · calc
      |zetaS T| ≤
          0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 :=
        leaf_row_two_bound_F6927 hT hlow hord
      _ ≤ min (0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817)
          (0.105234 * Real.log T + 0.214408 * Real.log (Real.log T) + 3.175432) :=
        min_le_left _ _
      _ ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 :=
        leaf_min_envelope_le_target_F6927 hx
  · calc
      |zetaS T| ≤
          0.105234 * Real.log T + 0.214408 * Real.log (Real.log T) + 3.175432 :=
        leaf_row_nine_bound_F6927 hT hhigh hord
      _ ≤ min (0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817)
          (0.105234 * Real.log T + 0.214408 * Real.log (Real.log T) + 3.175432) :=
        min_le_right _ _
      _ ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 :=
        leaf_min_envelope_le_target_F6927 hx

example : type_of% @hsw_S_F6927 = type_of% @hsw_S := rfl

end LeanLab.HelfgottMajor.BookZeroS1127

#print axioms LeanLab.HelfgottMajor.BookZeroS1127.hsw_S_F6927
