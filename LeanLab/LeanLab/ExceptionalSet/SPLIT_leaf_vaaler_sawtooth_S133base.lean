import LeanLab.ExceptionalSet.Feed1122p3_S133_vaaler

/-!
Split of `leaf_vaaler_sawtooth_S133base` into its coefficient norm bound, the identification
of the finite Fourier sum with the explicit trigonometric approximation, the Fejer kernel
identity, and the pointwise majorant estimate for that explicit approximation.
The assembly theorem has the same statement as the target statement.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)

/-- LEAF: the explicit Fourier coefficients of the trigonometric approximation have norm at
most one.  The nonzero coefficients are
`i/(2(H+1)) * (1 - |m|/(H+1)) * cot(pi m/(H+1)) + i sgn(m)/(2 pi (H+1))`, and the coefficient
at zero is zero. -/
theorem leaf_vaaler_coeff_bound (H : ℕ) (hH : 1 ≤ H) (m : ℤ) :
    ‖(if m = 0 then (0 : ℂ)
      else if |(m : ℝ)| ≤ (H : ℝ) then
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ))‖ ≤ 1 := by
  sorry

/-- LEAF: the finite Fourier sum with those explicit coefficients equals the trigonometric
approximation written as a Fejer convolution plus the two sine terms. -/
theorem leaf_vaaler_poly_eq_explicit (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ)
         else if |(m : ℝ)| ≤ (H : ℝ) then
           (Complex.I / (2 * ((H : ℂ) + 1))) *
               (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                   (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                    Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
             + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
                 (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
         else (0 : ℂ)) * eC ((m : ℝ) * t)
      = (((1 / ((H : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) H,
              ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
                (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
          + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
              Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
          - 1 / (2 * Real.pi) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * t)).re *
                Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
  sorry

/-- LEAF: the Fejer kernel identity, expressing the real cosine majorant as a scaled squared
norm of the geometric partial sum `sum_{k=0}^H e(k t)`. -/
theorem leaf_vaaler_fejer_identity (H : ℕ) (t : ℝ) :
    1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * t)
      = (1 / ((H : ℝ) + 1)) *
        ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2 := by
  sorry

/-- LEAF: the pointwise majorant estimate for the explicit sawtooth approximation.  The real
sawtooth differs from the explicit Fejer convolution expression by at most half the Fejer
kernel divided by `H + 1`, written here via the squared geometric sum. -/
theorem leaf_vaaler_error_bound (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) -
        (((1 / ((H : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) H,
              ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
                (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
          + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
              Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
          - 1 / (2 * Real.pi) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * t)).re *
                Real.sin (2 * Real.pi * t) : ℝ) : ℂ)‖
      ≤ 1 / (2 * ((H : ℝ) + 1)) *
          (1 / ((H : ℝ) + 1) *
            ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2) := by
  sorry

/-- Assembly: the split theorem has the target statement verbatim and follows from the four
leaves above without using the target theorem. -/
theorem leaf_vaaler_sawtooth_S133base_split : ∀ H : ℕ, 1 ≤ H →
    ∃ v : ℤ → ℂ, (∀ m, ‖v m‖ ≤ 1) ∧ ∀ t : ℝ,
      ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - ∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)‖ ≤
        1 / (2 * ((H : ℝ) + 1)) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * π * j * t)) := by
  intro H hH
  refine ⟨fun m => if m = 0 then (0 : ℂ)
      else if |(m : ℝ)| ≤ (H : ℝ) then
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ), ?_, ?_⟩
  · intro m
    exact leaf_vaaler_coeff_bound H hH m
  · intro t
    rw [leaf_vaaler_poly_eq_explicit H hH t]
    rw [leaf_vaaler_fejer_identity H t]
    exact leaf_vaaler_error_bound H hH t

end LeanLab.ExceptionalSet.Decomp553b
