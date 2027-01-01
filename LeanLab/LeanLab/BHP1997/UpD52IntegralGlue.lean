/-
P0069 page 43. Interval integration for the window in display 5.2.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.DecompC165d
open Complex
open scoped BigOperators

/-- The window integrand of 5.2 is interval integrable on any range that avoids t = 0. -/
theorem upD52_intble (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0) (χ : ℕ → ℂ) (c : ℕ → ℝ)
    (T a d : ℝ) (h0 : ∀ t ∈ Set.uIcc a d, t ≠ 0) :
    IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S, (c m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) MeasureTheory.volume a d := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ (fun m hm => ?_))) 2
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hS m hm
    refine Continuous.div continuous_const (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hm0 h.1
  · exact (by fun_prop : Continuous fun t : ℝ => T ^ 2 + t ^ 2).continuousOn
  · intro t ht
    have := h0 t ht
    positivity

/-- A window integral of 5.2 taken with reversed limits is at most 0. PROVED. -/
theorem upD52_reversed (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t) (a d : ℝ) (hda : d ≤ a) :
    (∫ t in a..d, F t) ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hda (fun t _ => hF t)
  linarith

end LeanLab.BHP1997.DecompC165d
