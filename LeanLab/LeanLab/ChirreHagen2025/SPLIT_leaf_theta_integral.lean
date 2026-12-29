import LeanLab.ChirreHagen2025.DecompJ611

/-!
Split of the prime-sum logarithmic bound into small leaves.
Route: Abel summation cut off at 6 on the primes 2, 3 and 5; one-sided
theta-envelope for the upper endpoint and for the integrand; elementary
antiderivative identities; one improper tail estimate; one scalar check.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ611

open Real ArithmeticFunction

/-- LEAF. Abel summation cut off at 6: the prime sum equals the elementary
parts for p = 2, 3 and 5, plus the upper boundary term, minus the cutoff
correction, plus one finite integral of theta over [6, x]. One identity. -/
theorem leaf_theta_integral_six_abel_identity (x : ℝ) (hx : 6 ≤ x) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) =
      Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 5 ^ 2 / 5 +
        Chebyshev.theta x * (Real.log x / x) -
        (Real.log 2 + Real.log 3 + Real.log 5) * (Real.log 6 / 6) +
        ∫ t in (6 : ℝ)..x, Chebyshev.theta t * (Real.log t - 1) / t ^ 2 := sorry

/-- LEAF. One-sided theta-envelope: for y ≥ 6, under RH, theta y is at most
y plus the explicit square-root term. The analytic input for the upper
endpoint and for the integrand comparison. One inequality. -/
theorem leaf_theta_integral_six_envelope (y : ℝ) (hy : 6 ≤ y) (hRH : RiemannHypothesis) :
    Chebyshev.theta y ≤ y + Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := sorry

/-- LEAF. Boundary term at the upper endpoint: multiply the envelope by
log x / x ≥ 0, valid for x ≥ 10 ^ 13. One estimate. -/
theorem leaf_theta_integral_six_boundary (x : ℝ) (hx : 10 ^ 13 ≤ x) (hRH : RiemannHypothesis) :
    Chebyshev.theta x * (Real.log x / x) ≤
      Real.log x + Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) := sorry

/-- LEAF. Integrand comparison: on [6, x] the factor (log t - 1) / t ^ 2 is
nonnegative, so the theta integrand is dominated by the envelope integrand.
One inequality. -/
theorem leaf_theta_integral_six_integral_le (x : ℝ) (hx : 6 ≤ x) (hRH : RiemannHypothesis) :
    ∫ t in (6 : ℝ)..x, Chebyshev.theta t * (Real.log t - 1) / t ^ 2 ≤
      (∫ t in (6 : ℝ)..x, (Real.log t - 1) / t) +
        ∫ t in (6 : ℝ)..x, Real.sqrt t * Real.log t ^ 2 * (Real.log t - 1) / (8 * Real.pi * t ^ 2) := sorry

/-- LEAF. Elementary antiderivative: (log t - 1) / t integrates on [6, x] to
(log²x - log²6) / 2 - (log x - log 6). One identity. -/
theorem leaf_theta_integral_six_base_integral (x : ℝ) (hx : 6 ≤ x) :
    ∫ t in (6 : ℝ)..x, (Real.log t - 1) / t =
      (Real.log x ^ 2 - Real.log 6 ^ 2) / 2 - (Real.log x - Real.log 6) := sorry

/-- LEAF. Improper tail: the envelope integrand over [6, x] is at most the
improper integral over [6, ∞), which evaluates to under 3.175. One estimate. -/
theorem leaf_theta_integral_six_tail (x : ℝ) (hx : 6 ≤ x) :
    ∫ t in (6 : ℝ)..x, Real.sqrt t * Real.log t ^ 2 * (Real.log t - 1) / (8 * Real.pi * t ^ 2) ≤
      3.175 := sorry

/-- LEAF. Scalar constant: the cutoff-6 elementary constant together with
3.175 and 1 / 1000 is at most 3.5402. One numerical inequality. -/
theorem leaf_theta_integral_six_scalar :
    Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 5 ^ 2 / 5 -
        (Real.log 2 + Real.log 3 + Real.log 5) * (Real.log 6 / 6) + Real.log 6 -
        Real.log 6 ^ 2 / 2 + 3.175 + 1 / 1000 ≤ 3.5402 := sorry

/-- LEAF. Boundary decay: for x ≥ 10 ^ 13 the boundary overshoot
log x ^ 3 / (8 π √x) is at most 1 / 1000. One estimate. -/
theorem leaf_theta_integral_six_boundary_decay (x : ℝ) (hx : 10 ^ 13 ≤ x) :
    Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) ≤ 1 / 1000 := sorry

/-- Split of the prime-sum bound: proved from the leaves above with no sorry. -/
theorem leaf_theta_integral_split (x : ℝ) (hx : 10 ^ 13 ≤ x) (hRH : RiemannHypothesis) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) ≤
      Real.log x ^ 2 / 2 + 3.5402 := by
  have h6x : (6 : ℝ) ≤ x := by linarith
  have h1 := leaf_theta_integral_six_abel_identity x h6x
  have h3 := leaf_theta_integral_six_boundary x hx hRH
  have h4 := leaf_theta_integral_six_integral_le x h6x hRH
  have h5 := leaf_theta_integral_six_base_integral x h6x
  have h6 := leaf_theta_integral_six_tail x h6x
  have h7 := leaf_theta_integral_six_scalar
  have h8 := leaf_theta_integral_six_boundary_decay x hx
  rw [h1]
  linarith [h3, h4, h5, h6, h7, h8]
end LeanLab.ChirreHagen2025.DecompJ611
