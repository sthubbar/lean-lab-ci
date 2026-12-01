/-
AUDIT_unit_core_zero_lower1129. AI wrote the Lean code. Binary Goldbach is open.

Fable reset burst 2026-11-29, session S17, unit sweepA. Link between two lower bound
leaves of the burst for the core integral of the square of the prime series at the unit
modulus, P0093 page 160 display 6.1 read on the core of half width one over N:

* unit_core_zero_lower1129 of FALSE_localArc_core_small_residual_unit1622.lean, at the
  residual 0, on which five core leaves of U-1622 hang;
* unit_core_lower1129 of AUDIT_local_arc_core_unit1129.lean on the branch unitaudit1129,
  at the residual 4, which a further branch splits into a prime number theorem model.

The phase at the residual 4 differs from 1 by at most 32 over N on the core and the prime
series has modulus at most 4 N, so the two core integrals differ by at most 1024. Hence the
statement at the residual 4, taken here as a hypothesis since its file is not on main,
gives the statement of the LEAF at the residual 0 with half the constant. Both theorems
below are proved with standard axioms only; no open step is added.
-/
import LeanLab.Linnik1951.FALSE_localArc_core_small_residual_modulus1622

namespace LeanLab.Linnik1951

open Filter

/-- The core integral at the unit modulus and the residual 4 is at most the core integral
at the residual 0 plus 1024 in norm. -/
theorem core_four_le_zero_sw1129 (N : ℕ) (hN : 1 ≤ N) :
    ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ ≤
      ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ +
        1024 := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hP1 : ∀ z : ℝ,
      Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) = 1 := by
    intro z
    simp
  simp only [hP1, mul_one]
  have hPsub : ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        32 / (N : ℝ) := by
    intro z hz
    have e : (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) =
        Complex.I * ((8 * Real.pi * z : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e]
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    have hpi := Real.pi_le_four
    have hpos := Real.pi_pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi)]
    calc 8 * Real.pi * |z| ≤ 32 * (1 / (N : ℝ)) :=
          mul_le_mul (by linarith) hz (abs_nonneg z) (by norm_num)
      _ = 32 / (N : ℝ) := by ring
  have hcS : Continuous (primeFourier111 N) := continuous_prime_fourier111 N hN
  have hcP : Continuous (fun z : ℝ =>
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hcf : Continuous (fun z : ℝ => primeFourier111 N z ^ 2 *
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) :=
    (hcS.pow 2).mul hcP
  have hcg : Continuous (fun z : ℝ => primeFourier111 N z ^ 2) := hcS.pow 2
  have hle0 : -(1 / (N : ℝ)) ≤ 1 / (N : ℝ) := by
    have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    linarith
  have hD : ∀ z ∈ Set.uIoc (-(1 / (N : ℝ))) (1 / (N : ℝ)),
      ‖primeFourier111 N z ^ 2 *
        Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) -
          primeFourier111 N z ^ 2‖ ≤ 512 * (N : ℝ) := by
    intro z hz
    rw [Set.uIoc_of_le hle0] at hz
    have hzabs : |z| ≤ 1 / (N : ℝ) := abs_le.mpr ⟨hz.1.le, hz.2⟩
    have hS := prime_fourier_norm_le_sw1129 N hN z
    have hS2 : ‖primeFourier111 N z‖ ^ 2 ≤ (4 * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hS 2
    have e : primeFourier111 N z ^ 2 *
        Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) -
          primeFourier111 N z ^ 2 =
        primeFourier111 N z ^ 2 *
          (Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) - 1) := by
      ring
    rw [e, norm_mul, norm_pow]
    have h2 := hPsub z hzabs
    have h3 : ‖primeFourier111 N z‖ ^ 2 *
        ‖Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) - 1‖ ≤
          (4 * (N : ℝ)) ^ 2 * (32 / (N : ℝ)) :=
      mul_le_mul hS2 h2 (norm_nonneg _) (by positivity)
    have h4 : (4 * (N : ℝ)) ^ 2 * (32 / (N : ℝ)) = 512 * (N : ℝ) := by
      field_simp
      ring
    exact h3.trans (le_of_eq h4)
  have hsub := intervalIntegral.integral_sub
    (hcf.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / (N : ℝ))) (1 / (N : ℝ)))
    (hcg.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / (N : ℝ))) (1 / (N : ℝ)))
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hD
  have hlen : 1 / (N : ℝ) - -(1 / (N : ℝ)) = 2 / (N : ℝ) := by ring
  rw [hlen, abs_of_pos (by positivity), hsub] at hbound
  have h1024 : 512 * (N : ℝ) * (2 / (N : ℝ)) ≤ 1024 := by
    rw [mul_div_assoc', div_le_iff₀ hNp]
    linarith
  have htri := norm_sub_norm_le
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N z ^ 2 *
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N z ^ 2)
  linarith

/-- The statement of the LEAF unit_core_zero_lower1129, the lower bound at the residual 0,
follows from the same lower bound at the residual 4, which is the statement of the LEAF
unit_core_lower1129 of the branch unitaudit1129, with half the constant. CONDITIONAL ON
that statement, a hypothesis here. -/
theorem unit_core_zero_lower_of_four_sw1129
    (h4 : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖) :
    type_of% @unit_core_zero_lower1129 := by
  obtain ⟨c, hc, N0, h⟩ := h4
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (FALSEshoulder1622.eventual_facts17 (2048 / c) (by positivity))
  refine ⟨c / 2, by positivity, max N0 (max a 3), fun N hN => ?_⟩
  have hN0 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNa : a ≤ N :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_left a 3) (le_max_right N0 _)) hN)
  have hN3 : 3 ≤ N :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_right a 3) (le_max_right N0 _)) hN)
  obtain ⟨hfin, hσ1, hNgt1⟩ := ha N hNa
  have hlo := h N hN0
  have hc4 := core_four_le_zero_sw1129 N (by omega)
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hℓ1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNr]
    have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have he := Real.exp_one_lt_d9
    linarith
  have hσN : (N : ℝ) ^ (1 / 14 : ℝ) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ (1 / 14 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNgt1.le (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hℓ2 : (0 : ℝ) < Real.log (N : ℝ) ^ 2 := by positivity
  have hkey : 1024 ≤ c / 2 * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ hℓ2]
    have h2 : 2048 / c * Real.log (N : ℝ) ^ 17 < (N : ℝ) ^ (1 / 14 : ℝ) := hfin
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at h2
    have h3 : Real.log (N : ℝ) ^ 2 ≤ Real.log (N : ℝ) ^ 17 :=
      pow_le_pow_right₀ hℓ1 (by norm_num)
    have h5 : (N : ℝ) ^ (1 / 14 : ℝ) * c ≤ (N : ℝ) * c :=
      mul_le_mul_of_nonneg_right hσN hc.le
    linarith
  have e : c / 2 * (N : ℝ) / Real.log (N : ℝ) ^ 2 + c / 2 * (N : ℝ) / Real.log (N : ℝ) ^ 2 =
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by ring
  linarith

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.core_four_le_zero_sw1129
#print axioms LeanLab.Linnik1951.unit_core_zero_lower_of_four_sw1129
