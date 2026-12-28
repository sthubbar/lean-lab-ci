/- Shared Dirichlet polynomial estimates for P0069 page 43 display 5.2.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.SieveConditionsC165

namespace LeanLab.BHP1997.DQLeaf518Split
open Complex
open scoped BigOperators

/-- The line `Re s = 1/2` of Lemma 29 avoids `s = 0`. -/
theorem half_line_ne_zero (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- A Dirichlet polynomial is continuous on the line `Re s = 1/2`. -/
theorem dirichlet_poly_continuous (J : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ m ∈ J, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases hm : (m : ℂ) = 0
  · have : (fun t : ℝ => c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t; rw [hm, Complex.zero_cpow (half_line_ne_zero t)]; simp
    rw [this]; exact continuous_const
  · refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hm)) fun t => ?_
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (half_line_ne_zero t)).mpr hm

end LeanLab.BHP1997.DQLeaf518Split

namespace LeanLab.BHP1997.Fable1129M1Split
open Complex MeasureTheory
open scoped BigOperators

/-- Page 43, display 5.2: the integrand `|G(1/2+it)|^2 / (T2^2 + t^2)` over any finite set is
nonnegative, so its integral over an ordered range is nonnegative. -/
theorem integral52_nonneg (S : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) {a d : ℝ} (had : a ≤ d) :
    0 ≤ ∫ t in a..d, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2) :=
  intervalIntegral.integral_nonneg had fun t _ => by positivity

end LeanLab.BHP1997.Fable1129M1Split
