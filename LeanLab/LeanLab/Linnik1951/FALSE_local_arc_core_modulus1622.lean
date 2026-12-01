/-
FALSE_local_arc_core_modulus1622. AI wrote the Lean code. Binary Goldbach is open.

Fable reset burst 2026-11-29, session S17, unit sweepA. Conditional refutation of the leaf
local_arc_core_modulus1622 of SPLIT_arc_local_expansion1622.lean and of its pointwise form
local_arc_core_F663_forall of DecompF663.lean, from the single LEAF
unit_core_zero_lower1129 of FALSE_localArc_core_small_residual_unit1622.lean. No new open
step is added here.

Witness: modulus 2, residual 4. The target main term there is the singular coefficient
times the Ramanujan sum at 4 times the damped convolution at 4, a quantity bounded by a
constant M that does not depend on N. The core sum is the core integral around one half of
the square of the prime series against the phase at the residual 4. By the half shift
identity prime_half_shift453, P0093 page 155 equation 2.3 at denominator two, and since the
phase differs from 1 by at most 32 over N on the core, that integral differs from the core
integral around the origin at the residual 0 by at most 1064. So the lower bound of order
N over log squared N of the LEAF transfers, and the leaf bound N^(123/140) log^13 N fails.
The source, P0093 page 160 display 6.1 and page 161 displays 6.2 to 6.4, has no core of half
width one over N.

Proved here, standard axioms only: half_square_diff_sw1129, half_core_four_ge_sw1129,
bound_two_le_one_sw1129, not_core_modulus_body_of_lower_sw1129 and
not_core_F663_forall_body_of_lower_sw1129. The last two theorems of the file apply the
leaves as imported, so the kernel checks the leaf bodies.
Until the LEAF is proved the two leaves are QUESTIONS, expected false, and not FINDINGS.
-/
import LeanLab.Linnik1951.FALSE_localArc_core_small_residual_modulus1622
import LeanLab.Linnik1951.DecompF663

namespace LeanLab.Linnik1951

/-- The squares of the prime series at one half plus z and at z differ by at most
4 + 16 N in modulus, by the half shift identity. P0093 page 155 equation 2.3 at
denominator two. -/
theorem half_square_diff_sw1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    ‖primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 - primeFourier111 N z ^ 2‖ ≤
      4 + 16 * (N : ℝ) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have h := prime_half_shift453 N hN z
  rw [add_comm z (1 / 2)] at h
  have hS := prime_fourier_norm_le_sw1129 N hN z
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hexp : Real.exp (-(2 : ℝ) / N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hNp.le)
  have hsum : ‖primeFourier111 N ((1 : ℝ) / 2 + z) + primeFourier111 N z‖ ≤ 2 := by
    rw [h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, h2, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    linarith
  have hdiff : ‖primeFourier111 N ((1 : ℝ) / 2 + z) - primeFourier111 N z‖ ≤
      2 + 8 * (N : ℝ) := by
    have e : primeFourier111 N ((1 : ℝ) / 2 + z) - primeFourier111 N z =
        (primeFourier111 N ((1 : ℝ) / 2 + z) + primeFourier111 N z) -
          2 * primeFourier111 N z := by ring
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, h2]
    linarith
  have e2 : primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 - primeFourier111 N z ^ 2 =
      (primeFourier111 N ((1 : ℝ) / 2 + z) + primeFourier111 N z) *
        (primeFourier111 N ((1 : ℝ) / 2 + z) - primeFourier111 N z) := by ring
  rw [e2, norm_mul]
  calc ‖primeFourier111 N ((1 : ℝ) / 2 + z) + primeFourier111 N z‖ *
        ‖primeFourier111 N ((1 : ℝ) / 2 + z) - primeFourier111 N z‖
      ≤ 2 * (2 + 8 * (N : ℝ)) :=
        mul_le_mul hsum hdiff (norm_nonneg _) (by norm_num)
    _ = 4 + 16 * (N : ℝ) := by ring

/-- The core integral around one half at the residual 4 is at least the core integral
around the origin at the residual 0 minus 1064. -/
theorem half_core_four_ge_sw1129 (N : ℕ) (hN : 1 ≤ N) :
    ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ - 1064 ≤
      ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
          Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
            Complex.I))‖ := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hP1 : ∀ z : ℝ,
      Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) = 1 := by
    intro z
    simp
  simp only [hP1, mul_one]
  have hPper : ∀ z : ℝ,
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
        Complex.I) = Complex.exp (Complex.I * ((8 * Real.pi * z : ℝ) : ℂ)) := by
    intro z
    have e : (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) * Complex.I) =
        Complex.I * ((8 * Real.pi * z : ℝ) : ℂ) +
          ((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hPn : ∀ z : ℝ,
      ‖Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
        Complex.I)‖ = 1 := fun z => Complex.norm_exp_ofReal_mul_I _
  have hPsub : ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
        Complex.I) - 1‖ ≤ 32 / (N : ℝ) := by
    intro z hz
    rw [hPper z]
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    have hpi := Real.pi_le_four
    have hpos := Real.pi_pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi)]
    calc 8 * Real.pi * |z| ≤ 32 * (1 / (N : ℝ)) :=
          mul_le_mul (by linarith) hz (abs_nonneg z) (by norm_num)
      _ = 32 / (N : ℝ) := by ring
  have hcS : Continuous (primeFourier111 N) := continuous_prime_fourier111 N hN
  have hcSh : Continuous (fun z : ℝ => primeFourier111 N ((1 : ℝ) / 2 + z)) :=
    hcS.comp (continuous_const.add continuous_id)
  have hcP : Continuous (fun z : ℝ =>
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
        Complex.I)) := by
    fun_prop
  have hcf : Continuous (fun z : ℝ => primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
        Complex.I)) := (hcSh.pow 2).mul hcP
  have hcg : Continuous (fun z : ℝ => primeFourier111 N z ^ 2) := hcS.pow 2
  have hle0 : -(1 / (N : ℝ)) ≤ 1 / (N : ℝ) := by
    have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    linarith
  have hD : ∀ z ∈ Set.uIoc (-(1 / (N : ℝ))) (1 / (N : ℝ)),
      ‖primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
        Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
          Complex.I) - primeFourier111 N z ^ 2‖ ≤ 4 + 528 * (N : ℝ) := by
    intro z hz
    rw [Set.uIoc_of_le hle0] at hz
    have hzabs : |z| ≤ 1 / (N : ℝ) := abs_le.mpr ⟨hz.1.le, hz.2⟩
    have hS := prime_fourier_norm_le_sw1129 N hN z
    have hS2 : ‖primeFourier111 N z‖ ^ 2 ≤ (4 * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hS 2
    have e : primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
        Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
          Complex.I) - primeFourier111 N z ^ 2 =
        (primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 - primeFourier111 N z ^ 2) *
          Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
            Complex.I) +
        primeFourier111 N z ^ 2 *
          (Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
            Complex.I) - 1) := by ring
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, hPn z, mul_one, norm_pow]
    have h1 := half_square_diff_sw1129 N hN z
    have h2 := hPsub z hzabs
    have h3 : ‖primeFourier111 N z‖ ^ 2 *
        ‖Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
          Complex.I) - 1‖ ≤ (4 * (N : ℝ)) ^ 2 * (32 / (N : ℝ)) :=
      mul_le_mul hS2 h2 (norm_nonneg _) (by positivity)
    have h4 : (4 * (N : ℝ)) ^ 2 * (32 / (N : ℝ)) = 512 * (N : ℝ) := by
      field_simp
      ring
    linarith
  have hsub := intervalIntegral.integral_sub
    (hcf.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / (N : ℝ))) (1 / (N : ℝ)))
    (hcg.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / (N : ℝ))) (1 / (N : ℝ)))
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hD
  have hlen : 1 / (N : ℝ) - -(1 / (N : ℝ)) = 2 / (N : ℝ) := by ring
  rw [hlen, abs_of_pos (by positivity), hsub] at hbound
  have h1064 : (4 + 528 * (N : ℝ)) * (2 / (N : ℝ)) ≤ 1064 := by
    rw [mul_div_assoc', div_le_iff₀ hNp]
    linarith
  have htri := norm_sub_norm_le
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N z ^ 2)
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
        Complex.I))
  rw [norm_sub_rev] at htri
  linarith

/-- The error size of the local expansion at the modulus 2 is at most the error size at
the unit modulus. -/
theorem bound_two_le_one_sw1129 (c : ℝ) (hc : 0 < c) (N : ℕ) (hN1 : (1 : ℝ) < (N : ℝ)) :
    c * (N : ℝ) * Real.log (N : ℝ) ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
          1 / Real.sqrt (((2 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) ≤
      c * (N : ℝ) * Real.log (N : ℝ) ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
          1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hτ : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNr _
  have hℓ0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1.le
  have hspos : 0 < Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by
    rw [Nat.cast_one, one_mul]
    exact Real.sqrt_pos.mpr hτ
  have hcast : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
  have hs : Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) ≤
      Real.sqrt (((2 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcast hτ.le)
  have hdiv : 1 / Real.sqrt (((2 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) ≤
      1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) :=
    one_div_le_one_div_of_le hspos hs
  have hcoef : 0 ≤ c * (N : ℝ) * Real.log (N : ℝ) ^ 13 :=
    mul_nonneg (mul_nonneg hc.le hNr.le) (pow_nonneg hℓ0 13)
  exact mul_le_mul_of_nonneg_left (by linarith) hcoef

/-- The damped main term has modulus at most the product of the moduli of its first two
factors and the absolute value of the convolution, whenever the damping exponent is not
positive. -/
theorem main_norm_le_sw1129 (a r : ℂ) (x L : ℝ) (hx : x ≤ 0) :
    ‖a * r * ((Real.exp x * L : ℝ) : ℂ)‖ ≤ ‖a‖ * ‖r‖ * |L| := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr hx))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- FALSE given the LEAF. The conclusion body of local_arc_core_modulus1622, copied
verbatim, is refuted from the statement of the LEAF unit_core_zero_lower1129, at the
modulus 2 and the residual 4, where the target main term is bounded. No GRH is used. -/
theorem not_core_modulus_body_of_lower_sw1129
    (hL : type_of% @unit_core_zero_lower1129) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → 2 ≤ q → ∀ n : ℤ,
        (4 : ℤ) ≤ n →
        n ≤ N →
        ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) - ((((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat * ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨c0, hc0, N1, hl⟩ := hL
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M =
      ‖(((ArithmeticFunction.moebius 2 : ℝ) ^ 2 / ((2 : ℕ).totient : ℝ) ^ 2 : ℝ) : ℂ)‖ *
        ‖LeanLab.Perelli1996.Ramanujan103.ramanujanSum 2 (4 : ℤ).toNat‖ *
          |logConvolution1622 (4 : ℤ).toNat| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hlow : ∃ c0' : ℝ, 0 < c0' ∧ ∃ N1' : ℕ, ∀ N : ℕ, N1' < N →
      c0' * (N : ℝ) / Real.log N ^ 2 - (1064 + M) ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
              Complex.I))‖ - M := by
    refine ⟨c0, hc0, max N1 1, fun N hN => ?_⟩
    have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hN1' : 1 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right N1 1) hN)
    have ha := hl N hN1
    have hb := half_core_four_ge_sw1129 N hN1'
    linarith
  obtain ⟨N, hN0, hN1, hbig⟩ := exceeds_abs_sw1129
    (fun N : ℕ => ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
              Complex.I))‖ - M) (1064 + M) (by linarith) hlow c hc (max N0 1024)
  have hNN0 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN0
  have hN1024 : 1024 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN0)
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hle := h N hNN0 2 (by norm_num) (two_le_tenth_sw1129 N hN1024) le_rfl (4 : ℤ)
    le_rfl (by exact_mod_cast (show 4 ≤ N by omega))
  rw [two_sum_sw1129 N 2 rfl 4] at hle
  have h1 := (norm_sub_norm_le _ _).trans hle
  have hmain := main_norm_le_sw1129
    (((ArithmeticFunction.moebius 2 : ℝ) ^ 2 / ((2 : ℕ).totient : ℝ) ^ 2 : ℝ) : ℂ)
    (LeanLab.Perelli1996.Ramanujan103.ramanujanSum 2 (4 : ℤ).toNat)
    (-((4 : ℤ).toNat : ℝ) / N) (logConvolution1622 (4 : ℤ).toNat)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hNr.le)
  rw [← hM] at hmain
  have hB := bound_two_le_one_sw1129 c hc N hN1
  have hbig' : c * (N : ℝ) * Real.log (N : ℝ) ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
          1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) <
      ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
              Complex.I))‖ - M := hbig
  linarith

/-- FALSE given the LEAF. The conclusion body of local_arc_core_F663_forall, copied
verbatim, is the body of local_arc_core_modulus1622 at the constant 1 and the threshold 8,
so it is refuted from the statement of the LEAF as well. -/
theorem not_core_F663_forall_body_of_lower_sw1129
    (hL : type_of% @unit_core_zero_lower1129) : ¬ (
    ∀ N : ℕ, 8 < N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → 2 ≤ q → ∀ n : ℤ,
      (4 : ℤ) ≤ n → n ≤ N →
      ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((a : ℝ) / q + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) -
        ((((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
          LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat *
          ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ))‖ ≤
        (1 : ℝ) * (N : ℝ) * Real.log N ^ 13 *
          (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) :=
  fun h => not_core_modulus_body_of_lower_sw1129 hL ⟨1, one_pos, 8, h⟩

/-- The leaf local_arc_core_modulus1622 itself gives False from the LEAF, for any proofs
of its two hypotheses. The leaf is used as imported, so the kernel checks the leaf body. -/
theorem core_modulus_false_of_lower_sw1129 (hG : LeanLab.DERZ1997.GRH)
    (hM : MellinBound280) (hL : type_of% @unit_core_zero_lower1129) : False :=
  not_core_modulus_body_of_lower_sw1129 hL (local_arc_core_modulus1622 hG hM)

/-- The leaf local_arc_core_F663_forall itself gives False from the LEAF, for any proofs
of its two hypotheses. -/
theorem core_F663_forall_false_of_lower_sw1129 (hG : LeanLab.DERZ1997.GRH)
    (hM : MellinBound280) (hL : type_of% @unit_core_zero_lower1129) : False :=
  not_core_F663_forall_body_of_lower_sw1129 hL (local_arc_core_F663_forall hG hM)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.half_square_diff_sw1129
#print axioms LeanLab.Linnik1951.half_core_four_ge_sw1129
#print axioms LeanLab.Linnik1951.bound_two_le_one_sw1129
#print axioms LeanLab.Linnik1951.main_norm_le_sw1129
#print axioms LeanLab.Linnik1951.not_core_modulus_body_of_lower_sw1129
#print axioms LeanLab.Linnik1951.not_core_F663_forall_body_of_lower_sw1129
#print axioms LeanLab.Linnik1951.core_modulus_false_of_lower_sw1129
#print axioms LeanLab.Linnik1951.core_F663_forall_false_of_lower_sw1129
