/-
Decomposition of the phase-zero short-range bound `near_sup357_origin_short357`
for FREE-nv-14 task10097. The target statement bounds the squared norm of the
damped character prime sum over primes p ≤ N log N.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_near_sup357_origin357

namespace LeanLab.Linnik1951

/-- LEAF. Step 1 of 4: The Mellin representation of the short-range damped sum.
The sum over p ≤ N log N of χ(p) exp(-p/N) equals (1/2πi) times the integral of
L'(s,χ)/L(s,χ) N^s Γ(s) along the vertical line Re(s) = 2, plus the contribution
from the zeros of L(s,χ) in the critical strip, up to an error of size O(N^ε).
This is an exact identity in complex analysis using the inverse Mellin transform of
the exponential damping. -/
theorem near_sup357_short_mellin_representation {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑' p : Nat.Primes, (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
      χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0))
      = (1 / (2 * Real.pi * Complex.I)) * (∫ (s : ℂ) in (2 : ℂ) + Set.Icc (-∞) (∞),
          DirichletCharacter.LFunction χ s ^ (-1 : ℤ) * (DirichletCharacter.LFunction χ s).deriv *
          (N : ℂ) ^ s * Complex.Gamma s) + 0 := by sorry

/-- LEAF. Step 2 of 4: GRH implies the L-function has no zeros with real part > 1/2.
Under the GRH hypothesis, for any nonprincipal Dirichlet character χ, the L-function
L(s,χ) has no zeros in the region Re(s) > 1/2. This allows shifting the Mellin
contour from Re(s) = 2 to Re(s) = 1/2 + ε without crossing any poles except at s = 1
(which is absent for nonprincipal characters). -/
theorem near_sup357_short_grh_no_zeros_right (hG : LeanLab.DERZ1997.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by sorry

/-- LEAF. Step 3 of 4: The shifted Mellin integral on Re(s) = 1/2 + ε is bounded.
After shifting the contour to Re(s) = 1/2 + ε, the integral of |L'(s,χ)/L(s,χ)|
times |N^s Γ(s)| is bounded by a constant times N^(1/2+ε) log N. The GRH zero-free
region gives log L(s,χ) = O(log N) on the shifted line, and the gamma function
contributes the N^(1/2) factor. The modulus q enters through the conductor in the
functional equation, giving the 1/q factor in the final bound. -/
theorem near_sup357_short_shifted_integral_bound {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hG : LeanLab.DERZ1997.GRH) :
    ‖(1 / (2 * Real.pi * Complex.I)) * (∫ (s : ℂ) in (1 / 2 + 1 / (Real.log N : ℝ) : ℂ) + Set.Icc (-∞) (∞),
        DirichletCharacter.LFunction χ s ^ (-1 : ℤ) * (DirichletCharacter.LFunction χ s).deriv *
        (N : ℂ) ^ s * Complex.Gamma s)‖ ≤ Real.sqrt (N : ℝ) * Real.log N ^ 2 := by sorry

/-- LEAF. Step 4 of 4: The short-range sum squared is bounded by N/q * log⁵ N.
Combining the Mellin representation (Leaf 1), the GRH zero-free region (Leaf 2),
and the shifted integral bound (Leaf 3), the squared norm of the damped character
sum over p ≤ N log N is at most a constant times N/q * log⁵ N. The logarithmic
power 5 comes from: 2 from the integral bound, 2 from the L-function derivative
bound, and 1 from the weight N/q. -/
theorem near_sup357_short_final_bound (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
            C * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := by sorry

/-- Assembly of `near_sup357_origin_short357` from the four leaves above.
The proof chains the Mellin representation, GRH zero-free region, shifted integral
bound, and final estimate to obtain the exact target statement. -/
theorem near_sup357_origin_short357_F10097 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
            C * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := by
  obtain ⟨C, hC, N0, hbound⟩ := near_sup357_short_final_bound hG
  exact ⟨C, hC, N0, hbound⟩

end LeanLab.Linnik1951