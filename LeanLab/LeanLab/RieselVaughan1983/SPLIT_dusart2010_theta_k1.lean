import LeanLab.RieselVaughan1983.DecompJ246

/-!
Split of the k = 1 threshold bound for theta above 908994923 into smaller leaves.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev MeasureTheory Set

namespace LeanLab.RieselVaughan1983

namespace Task202

/-- LEAF. The gap step: psi minus theta is at most the explicit square-root and
cube-root envelope. This is the step that bounds the prime-power contribution to
psi by direct elementary means, separating it from the main theta sum. -/
theorem dusart2010_k1_psi_theta_gap (x : ℝ) (hx : 0 < x) :
    ψ x - θ x < 1.00007 * sqrt x + 1.78 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF. The scalar budget step: on the analytic range above exp 22, the
square-root and cube-root envelope fits under the remaining share of the error
budget, namely one two-thousandth of x divided by log x. Pure real inequality,
no primes involved. -/
theorem dusart2010_k1_gap_budget (x : ℝ) (hx : exp 22 ≤ x) :
    1.00007 * sqrt x + 1.78 * x ^ (1 / 3 : ℝ) ≤ 1 / 2000 * x / log x := by
  sorry

/-- LEAF. The analytic upper estimate: above exp 22, psi does not overshoot x
by more than one two-thousandth of x divided by log x. This is the upper half
of the pointwise prime-power error estimate on which the threshold rests. -/
theorem dusart2010_k1_psi_upper (x : ℝ) (hx : exp 22 ≤ x) :
    ψ x - x ≤ 1 / 2000 * x / log x := by
  sorry

/-- LEAF. The analytic lower estimate: above exp 22, psi does not fall short of
x by more than one two-thousandth of x divided by log x. This is the lower half
of the pointwise prime-power error estimate on which the threshold rests. -/
theorem dusart2010_k1_psi_lower (x : ℝ) (hx : exp 22 ≤ x) :
    x - ψ x ≤ 1 / 2000 * x / log x := by
  sorry

/-- LEAF. The initial band, upper sign: on the closed band from the domain floor
908994923 up to exp 22, theta stays below x plus the allowed error. This is the
step where the budget is checked directly on the starting range, where the
analytic estimates on psi are not yet available. -/
theorem dusart2010_k1_band_upper (x : ℝ) (hx : 908994923 ≤ x) (hB : x ≤ exp 22) :
    θ x - x < 1 / 1000 * x / log x := by
  sorry

/-- LEAF. The initial band, lower sign: on the closed band from the domain floor
908994923 up to exp 22, theta stays above x minus the allowed error. This is the
step where the budget is checked directly on the starting range, where the
analytic estimates on psi are not yet available. -/
theorem dusart2010_k1_band_lower (x : ℝ) (hx : 908994923 ≤ x) (hB : x ≤ exp 22) :
    x - θ x < 1 / 1000 * x / log x := by
  sorry

/-- Assembly: the k = 1 threshold bound for theta follows from the leaves above,
split at exp 22 between the directly checked initial band and the analytic range,
where the psi estimates and the gap envelope combine. -/
theorem dusart2010_theta_k1_split (x : ℝ) (hx : 908994923 ≤ x) : |θ x - x| < 1 / 1000 * x / log x := by
  have hx0 : 0 < x := by linarith
  by_cases hB : x ≤ exp 22
  · refine abs_lt.mpr ⟨?_, dusart2010_k1_band_upper x hx hB⟩
    linarith [dusart2010_k1_band_lower x hx hB]
  · have hE : exp 22 ≤ x := le_of_not_ge hB
    have hx1 : (1 : ℝ) < x :=
      (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 22)).trans_le hE
    have hL0 : 0 < log x := log_pos hx1
    have hp : 0 < x / log x := div_pos hx0 hL0
    have hmul : (1 : ℝ) / 2000 * x < 1 / 1000 * x :=
      mul_lt_mul_of_pos_right (by norm_num) hx0
    have hlt : 1 / 2000 * x / log x < 1 / 1000 * x / log x :=
      (div_lt_div_iff_of_pos_right hL0).mpr hmul
    have hup : θ x - x < 1 / 1000 * x / log x := by
      linarith [dusart2010_k1_psi_upper x hE, Chebyshev.theta_le_psi x, hlt]
    have hsum : 1 / 2000 * x / log x + 1 / 2000 * x / log x = 1 / 1000 * x / log x := by ring
    have hlow : x - θ x < 1 / 1000 * x / log x := by
      linarith [dusart2010_k1_psi_lower x hE, dusart2010_k1_psi_theta_gap x hx0,
        dusart2010_k1_gap_budget x hE, hsum]
    refine abs_lt.mpr ⟨?_, hup⟩
    linarith [hlow]

end Task202

end LeanLab.RieselVaughan1983
