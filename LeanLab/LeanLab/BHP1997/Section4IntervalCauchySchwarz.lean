/-
P0069 page 24, display 4.1. Interval Cauchy-Schwarz for the height integral.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp528a

namespace LeanLab.BHP1997.Section4IntervalCauchySchwarz

open MeasureTheory

/-- Cauchy-Schwarz in the height with the hypotheses the leaf leaves out: `f` and its
square are interval integrable. Then the square of the integral is at most the length
of the range times the integral of the square. Proof: the integral of `(f - c)^2` is
nonnegative for the mean value `c`. Nonnegativity of `f` is not needed. -/
theorem cauchy_schwarz_of_intervalIntegrable (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf1 : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h
    simp
  have hd : 0 < b - a := by linarith
  have key : ∀ c : ℝ, 0 ≤ (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) +
      c ^ 2 * (b - a) := by
    intro c
    have h0 : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have e : ∫ t in a..b, (f t - c) ^ 2 =
        (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) := by
      have e1 : (fun t => (f t - c) ^ 2) = fun t => f t ^ 2 - 2 * c * f t + c ^ 2 := by
        funext t; ring
      rw [e1, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hf2 (hf1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    linarith
  have hk := key ((∫ t in a..b, f t) / (b - a))
  have e3 : (∫ t in a..b, f t ^ 2) -
      2 * ((∫ t in a..b, f t) / (b - a)) * (∫ t in a..b, f t) +
      ((∫ t in a..b, f t) / (b - a)) ^ 2 * (b - a) =
      (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 / (b - a) := by
    field_simp
    ring
  rw [e3] at hk
  have h4 : (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, f t ^ 2 := by linarith
  rw [div_le_iff₀ hd] at h4
  linarith

/-- The same inequality for a continuous `f`, which is the case the split uses: the
norm of a finite Dirichlet polynomial is continuous in the height. -/
theorem cauchy_schwarz_of_continuous (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 :=
  cauchy_schwarz_of_intervalIntegrable f a b hab (hf.intervalIntegrable a b)
    ((hf.pow 2).intervalIntegrable a b)

end LeanLab.BHP1997.Section4IntervalCauchySchwarz
