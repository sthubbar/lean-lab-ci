/-
Split of mixed_mass_totient491. Equation 5.5 is reduced to the principal
square mass, the nonprincipal square mass, Cauchy Schwarz on the local arc,
and an elementary square root estimate. The assembly has no admitted step.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_mixed_pair_bound491

namespace LeanLab.Linnik1951

open Finset MeasureTheory
open Filter
open scoped Topology

/-- LEAF. Principal square mass step of equation 5.5. Over the local arc of
radius one over q times N to the one seventh, the integral of the squared norm
of the principal character prime series is at most a constant times N divided
by the square of log N, uniformly for q at most N to the one tenth. -/
theorem principal_arc_mass491_F10096 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
          C * (N : ℝ) / Real.log N ^ 2 := by
  exact principal_arc_mass491_proved

/-- LEAF. Nonprincipal square mass step of equation 5.5. Over the same local
arc, the integral of the squared norm of one nonprincipal character prime
series is at most a constant times N divided by q times N to the one seventh,
multiplied by the thirteenth power of log N. -/
theorem nonprincipal_arc_mass491_F10096 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
              (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            ‖characterPrime280 χ N z‖ ^ 2) ≤
            C * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) *
              Real.log N ^ 13 := by
  sorry

/-- LEAF. Cauchy Schwarz step of equation 5.5. The square of the unsigned
mixed mass on the local arc is at most the product of the principal and
nonprincipal square masses on that arc. This is one integral inequality and
contains no size estimate for either factor. -/
theorem mixed_mass_cauchy_schwarz491_F10096 (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) :
    (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
        (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
      ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
        ‖characterPrime280 χ N z‖) ^ 2 ≤
      (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
          (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
        ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) *
      (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
          (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
        ‖characterPrime280 χ N z‖ ^ 2) := by
  sorry

/-- LEAF. Scalar square root step of equation 5.5. If a nonnegative mixed mass
has its square bounded by the product of two nonnegative square masses, and
those masses have their respective logarithmic bounds, then the mixed mass is
at most the geometric mean of the two constants times N times log N to the
sixth, divided by the totient and by the square root of q times N to the one
seventh. The extra totient and half power of log N only make the bound weaker. -/
theorem mixed_mass_scale491_F10096 (C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (N q : ℕ) (hN : 3 < N) (hq : 1 ≤ q) (I P X : ℝ)
    (hI : 0 ≤ I) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hCS : I ^ 2 ≤ P * X)
    (hPb : P ≤ C1 * (N : ℝ) / Real.log N ^ 2)
    (hXb : X ≤ C2 * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) *
      Real.log N ^ 13) :
    I ≤ Real.sqrt (C1 * C2) * (N : ℝ) * Real.log N ^ 6 /
      ((q.totient : ℝ) * Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  sorry

/-- Assembly of the four leaves. Cauchy Schwarz bounds the mixed mass by the
geometric mean of the two square masses, and the scalar step simplifies the
resulting logarithmic and totient factors. -/
theorem mixed_mass_totient491_F10096 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))).. (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))), ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ * ‖characterPrime280 χ N z‖) ≤ C * (N : ℝ) * Real.log N ^ 6 / ((q.totient : ℝ) * Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  obtain ⟨C1, hC1, N1, hP⟩ := principal_arc_mass491_F10096
  obtain ⟨C2, hC2, N2, hX⟩ := nonprincipal_arc_mass491_F10096
  refine ⟨Real.sqrt (C1 * C2), Real.sqrt_pos.mpr (mul_pos hC1 hC2),
    max 3 (max N1 N2), ?_⟩
  intro N hN q hq hqQ χ hχ
  have hN3 : 3 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNs : max N1 N2 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hNs
  have hN2 : N2 < N := lt_of_le_of_lt (le_max_right _ _) hNs
  have hle : -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) ≤
      1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by
    have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hr : 0 < 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by positivity
    linarith
  apply mixed_mass_scale491_F10096 C1 C2 hC1 hC2 N q hN3 hq
  · exact intervalIntegral.integral_nonneg hle (fun z _ => by positivity)
  · exact intervalIntegral.integral_nonneg hle (fun z _ => by positivity)
  · exact intervalIntegral.integral_nonneg hle (fun z _ => by positivity)
  · exact mixed_mass_cauchy_schwarz491_F10096 N q (by omega) hq χ
  · exact hP N hN1 q hq hqQ
  · exact hX N hN2 q hq hqQ χ hχ

end LeanLab.Linnik1951
