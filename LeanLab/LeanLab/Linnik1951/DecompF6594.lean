import LeanLab.Linnik1951.AUDIT_local_arc_core_unit1129

namespace LeanLab.Linnik1951

/-- LEAF: the damped prime series on the core is modeled by N over log N divided by one plus two pi i N z, uniformly on the interval of radius one over N. The relative error is controlled by any positive tolerance after a sufficiently large threshold. This is the prime counting estimate at the unit modulus. -/
theorem F6594_prime_model :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ z : ℝ,
      |z| ≤ 1 / (N : ℝ) →
      ‖primeFourier111 N z -
          (((N : ℝ) / Real.log N : ℝ) : ℂ) /
            (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ε * ((N : ℝ) / Real.log N) := by
  sorry

/-- LEAF: on the core at the residual four the exponential phase differs from one by at most eight pi over N. This is the elementary estimate for the difference of two complex exponentials. -/
theorem F6594_phase_control (N : ℕ) :
    ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        8 * Real.pi / (N : ℝ) := by
  sorry

/-- LEAF: the phase weighted square of the damped prime series differs from the square of the model by at most one hundredth of the model scale squared. This uses the prime model and the phase estimate. -/
theorem F6594_pointwise_control (N : ℕ) (hN : 21000 < N) :
    ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖(primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) -
          ((((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 *
            (1 / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)) ^ 2)‖ ≤
        (((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 * (1 / 100) := by
  sorry

/-- LEAF: the integral error between the phase weighted prime square and the rescaled model is at most one fiftieth of the model scale squared divided by N. This uses the pointwise estimate and the length of the core. -/
theorem F6594_integral_error (N : ℕ) (hN : 21000 < N)
    (hpoint : ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖(primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) -
          ((((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 *
            (1 / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)) ^ 2)‖ ≤
        (((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 * (1 / 100)) :
    ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N z ^ 2 *
            Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) -
        (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          ((((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 *
            (1 / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)) ^ 2))‖ ≤
      (((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 * (1 / (50 * (N : ℝ))) := by
  sorry

/-- LEAF: the integral of the rescaled model over the core equals the model scale squared divided by N times two over one plus four pi squared. This is the elementary evaluation of the rational model integral. -/
theorem F6594_scaled_model (N : ℕ) (hN : 1 ≤ N) :
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
      ((((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 *
        (1 / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)) ^ 2)) =
      (((N : ℝ) / Real.log N : ℝ) : ℂ) ^ 2 / (N : ℝ) *
        ((2 / (1 + 4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  sorry

/-- The core integral at the unit modulus and the residual four is at least a positive
constant times N over log squared N for all sufficiently large N. -/
theorem unit_core_lower1129_F6594 :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  obtain ⟨Nmodel, hmodel⟩ := F6594_prime_model (1 / 600) (by norm_num)
  refine ⟨1 / 100, by norm_num, max Nmodel 21000, fun N hN => ?_⟩
  have hNmodel : Nmodel < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNbig : (21000 : ℕ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNbig
  have hN1 : (1 : ℕ) ≤ N := by omega
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hpt := F6594_pointwise_control N hNbig
  have herr := F6594_integral_error N hNbig hpt
  have hmint := F6594_scaled_model N hN1
  let Af : ℝ := (N : ℝ) / Real.log N
  let fint : ℂ :=
    ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
      primeFourier111 N z ^ 2 *
        Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)
  let hint : ℂ :=
    ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
      (((Af : ℝ) : ℂ) ^ 2 *
        (1 / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)) ^ 2)
  have hAf : Af = (N : ℝ) / Real.log N := rfl
  have hApos : 0 < Af := by
    rw [hAf]
    exact div_pos hNpos hlog
  have hmint' : hint = (((Af : ℝ) : ℂ) ^ 2 / (N : ℝ)) *
      ((2 / (1 + 4 * Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [hint, hAf]
    exact hmint
  have hnh : ‖hint‖ = (Af ^ 2 / (N : ℝ)) * (2 / (1 + 4 * Real.pi ^ 2)) := by
    rw [hmint', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have herr' : ‖fint - hint‖ ≤ (Af ^ 2 / (N : ℝ)) * (1 / 50) := by
    rw [herr]
    have hA2 : ((N : ℝ) / Real.log N : ℝ) ^ 2 = Af ^ 2 := by rw [hAf]; rfl
    rw [hA2]
    have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < N)
    field_simp
  have htri := norm_sub_norm_le hint fint
  rw [norm_sub_rev, herr'] at htri
  have hK : (6 / 125 : ℝ) ≤ 2 / (1 + 4 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have hmain : (Af ^ 2 / (N : ℝ)) * (1 / 100) ≤ ‖fint‖ := by
    nlinarith
  have hscale : (Af ^ 2 / (N : ℝ)) * (1 / 100) =
      (1 / 100) * (N : ℝ) / Real.log N ^ 2 := by
    rw [hAf]
    field_simp
  rw [← hscale]
  exact hmain

end LeanLab.Linnik1951
