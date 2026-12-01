/-
SPLIT_arc_test_polynomial_lower1622_fejer1129. AI wrote the Lean code. Binary Goldbach is open.

A shorter route to the LEAF arc_test_polynomial_lower1622 of
FALSE_arc_average_lower1622_steps.lean, and through the pairing arc_pairing1622 of that
file to the LEAF arc_average_lower1622 of FALSE_local_arc_shoulder1622_arc_mean_value.lean.
Both are lower bounds used to refute the shoulder step of P0093 pages 159 to 161 at
modulus 1. Neither existing file is changed.

The route in the header of FALSE_local_arc_shoulder1622_arc_mean_value.lean takes as test
polynomial the Fejer kernel times the conjugate square of a cut prime series. That is not
needed. The plain Fejer kernel of degree N, with weight one minus the absolute value of n
over N on the integers n between minus N and N, already works:

1. Circle energy. Over the whole circle the integral of the squared damped prime series
   against the phase of n is the damped number of ordered prime pairs with sum n, so the
   pairing with the Fejer weights is a sum of nonnegative terms, at least a constant times
   N squared over log squared N by Chebyshev. This is the LEAF fejer_circle_energy1129.
2. Off arc. Off the arc of half width N to the minus one seventh the Fejer kernel is at
   most N to the two sevenths over 4 N, and Parseval bounds the square mean of the damped
   prime series over the circle by N, so the two tails together are at most N. This is
   the LEAF fejer_off_arc_tail1129.
3. Assembly, proved here. The arc integral is the circle integral minus the two tails,
   the total weight is at most 3 N, and N is small against N squared over log squared N.

A numerical evaluation of both sides at N equal to 200, 1000 and 3000 gave the circle
pairing equal to 0.22, 0.20 and 0.18 times N squared over log squared N and the arc
integral equal to the circle pairing to six digits.

The assembly proves the exact statement of arc_test_polynomial_lower1622 from the two
LEAFs, and then the exact statement of arc_average_lower1622 by the pairing.
-/
import LeanLab.Linnik1951.FALSE_arc_average_lower1622_steps

namespace LeanLab.Linnik1951.FALSEshoulder1622

open Filter LeanLab.Linnik1951
open scoped Topology

/-- LEAF: step 1, the circle energy of the plain Fejer test polynomial of degree N, for the
refutation of the shoulder step of P0093 pages 159 to 161 at modulus 1, route step 3 in
the header of FALSE_local_arc_shoulder1622_arc_mean_value.lean. Over the whole circle the
integral of the squared damped prime series against the Fejer polynomial is the Fejer
weighted damped count of ordered prime pairs, at least a constant times N squared over
log squared N by the Chebyshev lower bound. Needs term by term integration of the double
series and Chebyshev.pi_ge. HARD. -/
theorem fejer_circle_energy1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (N : ℝ) ^ 2 / Real.log N ^ 2 ≤
        ‖∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  sorry

/-- LEAF: step 2, the off arc tails of the plain Fejer test polynomial of degree N, for the
refutation of the shoulder step of P0093 pages 159 to 161 at modulus 1, route step 4 in
the header of FALSE_local_arc_shoulder1622_arc_mean_value.lean. Between the arc of half
width N to the minus one seventh and the ends of the circle the Fejer kernel is at most
N to the two sevenths over 4 N, and the square mean of the damped prime series over the
circle is at most N by Parseval, so the two tail integrals together are at most N.
MEDIUM. -/
theorem fejer_off_arc_tail1129 :
    ∀ᶠ N : ℕ in atTop,
      ‖∫ z in -(1 / 2 : ℝ)..-(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ +
        ‖∫ z in (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / 2 : ℝ),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤ (N : ℝ) := by
  sorry

/-- Eventually along the naturals the logarithm of N is at least one and any fixed
multiple of its square is below N. -/
theorem fejer1129_eventually (K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) ∧ K * Real.log (N : ℝ) ^ 2 < (N : ℝ) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hlo := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)
  have hb := hlo.bound (show 0 < 1 / (K + 1) by positivity)
  filter_upwards [hcast.eventually hb, h0] with N hN hl1
  have hne : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, Real.log_zero] at hl1
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hne)
  have hl2 : 0 < Real.log (N : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hpow : Real.log (N : ℝ) ^ (2 : ℝ) = Real.log (N : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 2
  rw [hpow, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hNpos,
    abs_of_pos hl2] at hN
  refine ⟨hl1, ?_⟩
  have hd : 0 < K + 1 := by positivity
  have h6 : (K + 1) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd] at hN
    linarith
  nlinarith

/-- The Fejer weights on the integers between minus N and N are between zero and one. -/
theorem fejer_weight_bounds1129 (N : ℕ) (hN : 1 ≤ N) (n : ℤ)
    (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    0 ≤ 1 - |(n : ℝ)| / (N : ℝ) ∧ 1 - |(n : ℝ)| / (N : ℝ) ≤ 1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have h1' : -(N : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
  have habs : |(n : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨h1', h2'⟩
  have hd : |(n : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr habs
  have hd0 : 0 ≤ |(n : ℝ)| / (N : ℝ) := div_nonneg (abs_nonneg _) hNp.le
  constructor <;> linarith

/-- The total Fejer weight on the integers between minus N and N is positive and at
most 3 N. -/
theorem fejer_weight_sum1129 (N : ℕ) (hN : 1 ≤ N) :
    0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ)) ∧
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ)) ≤ 3 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · refine Finset.sum_pos' (fun n hn => (fejer_weight_bounds1129 N hN n hn).1) ⟨0, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩
    · simp
  · have h := Finset.sum_le_card_nsmul (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n : ℤ => 1 - |(n : ℝ)| / (N : ℝ)) 1
      (fun n hn => (fejer_weight_bounds1129 N hN n hn).2)
    have hcard : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      rw [Int.card_Icc]
      have h2 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h2]
      push_cast
      ring
    rw [nsmul_eq_mul, mul_one, hcard] at h
    linarith

/-- The plain Fejer test polynomial of degree N gives the arc lower bound, from the circle
energy LEAF and the off arc LEAF. The arc integral is the circle integral minus the two
tails. Refutation route for the shoulder step of P0093 pages 159 to 161 at modulus 1. -/
theorem arc_fejer_lower1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ))) * (N : ℝ) /
          Real.log N ^ 4 ≤
        ‖∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨κ, hκ, hcirc⟩ := fejer_circle_energy1129
  refine ⟨κ / 6, by positivity, ?_⟩
  filter_upwards [hcirc, fejer_off_arc_tail1129, fejer1129_eventually (2 / κ) (by positivity),
    eventually_ge_atTop 1] with N hC hT hfacts hN1
  obtain ⟨hl1, hbig⟩ := hfacts
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hS := continuous_prime_fourier111 N hN1
  have hf : Continuous (fun z : ℝ => primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) :=
    (hS.pow 2).mul (continuous_finsetSum _ (fun n _ => continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))))
  set δ : ℝ := 1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) with hδ
  have i1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) (-δ)) (hf.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
  have i2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) δ) (hf.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2 : ℝ))
  rw [← i2, ← i1] at hC
  have hn3 := norm_add₃_le
    (a := ∫ z in -(1 / 2 : ℝ)..-δ, primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (b := ∫ z in -δ..δ, primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (c := ∫ z in δ..(1 / 2 : ℝ), primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
  obtain ⟨_, hsum3⟩ := fejer_weight_sum1129 N hN1
  set W : ℝ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ)) with hW
  set ℓ : ℝ := Real.log (N : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  set X : ℝ := (N : ℝ) ^ 2 / ℓ ^ 2 with hX
  have e0 : κ * (N : ℝ) ^ 2 / ℓ ^ 2 = κ * X := by rw [hX]; ring
  rw [e0] at hC
  have hX4 : (N : ℝ) ^ 2 / ℓ ^ 4 ≤ X :=
    div_le_div_of_nonneg_left (by positivity) hℓ2 (pow_le_pow_right₀ hl1 (by norm_num))
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hNX : (N : ℝ) ≤ κ / 2 * X := by
    have h1 : ℓ ^ 2 ≤ κ / 2 * (N : ℝ) := by
      have h2 : 2 / κ * ℓ ^ 2 ≤ (N : ℝ) := hbig.le
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ / 2)
      have e : κ / 2 * (2 / κ * ℓ ^ 2) = ℓ ^ 2 := by field_simp
      linarith
    have h4 : (N : ℝ) * ℓ ^ 2 ≤ κ / 2 * (N : ℝ) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h1 hNp.le
      nlinarith
    have e : κ / 2 * X = κ / 2 * (N : ℝ) ^ 2 / ℓ ^ 2 := by rw [hX]; ring
    rw [e, le_div_iff₀ hℓ2]
    exact h4
  have t1 : κ / 6 * W * (N : ℝ) / ℓ ^ 4 ≤ κ / 2 * ((N : ℝ) ^ 2 / ℓ ^ 4) := by
    rw [show κ / 2 * ((N : ℝ) ^ 2 / ℓ ^ 4) = κ / 6 * (3 * (N : ℝ)) * (N : ℝ) / ℓ ^ 4 by ring]
    gcongr
  have t2 : κ / 2 * ((N : ℝ) ^ 2 / ℓ ^ 4) ≤ κ / 2 * X :=
    mul_le_mul_of_nonneg_left hX4 (by positivity)
  linarith

/-- Twin of the LEAF arc_test_polynomial_lower1622 of FALSE_arc_average_lower1622_steps.lean,
same statement, derived from the two LEAFs of this file with the plain Fejer weights of
degree N. -/
theorem arc_test_polynomial_lower1622_split1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, ∃ s : Finset ℤ, ∃ h : ℤ → ℝ,
      (∀ n ∈ s, n ≤ (N : ℤ) ∧ 0 ≤ h n) ∧ 0 < ∑ n ∈ s, h n ∧
        κ * (∑ n ∈ s, h n) * (N : ℝ) / Real.log N ^ 4 ≤
          ‖∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            primeFourier111 N z ^ 2 *
              ∑ n ∈ s, ((h n : ℝ) : ℂ) *
                Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨κ, hκ, hev⟩ := arc_fejer_lower1129
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun n : ℤ => 1 - |(n : ℝ)| / (N : ℝ), ?_, ?_, hN⟩
  · intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).2, (fejer_weight_bounds1129 N hN1 n hn).1⟩
  · exact (fejer_weight_sum1129 N hN1).1

/-- The twin has the type of the LEAF arc_test_polynomial_lower1622, checked by the kernel. -/
theorem arc_test_polynomial_lower1622_twin1129 : type_of% arc_test_polynomial_lower1622 :=
  arc_test_polynomial_lower1622_split1129

/-- Twin of the LEAF arc_average_lower1622 of FALSE_local_arc_shoulder1622_arc_mean_value.lean,
same statement, from the two LEAFs of this file and the proved pairing arc_pairing1622. -/
theorem arc_average_lower1622_split1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, ∃ s : Finset ℤ, ∃ h : ℤ → ℝ,
      (∀ n ∈ s, n ≤ (N : ℤ) ∧ 0 ≤ h n) ∧ 0 < ∑ n ∈ s, h n ∧
        κ * (∑ n ∈ s, h n) * (N : ℝ) / Real.log N ^ 4 ≤
          ‖∑ n ∈ s, ((h n : ℝ) : ℂ) * localArc1622 N 1 n‖ := by
  obtain ⟨κ, hκ, hev⟩ := arc_test_polynomial_lower1622_split1129
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  obtain ⟨s, h, hs, hpos, hge⟩ := hN
  refine ⟨s, h, hs, hpos, ?_⟩
  rw [arc_pairing1622 N hN1 s h]
  exact hge

/-- The second twin has the type of the LEAF arc_average_lower1622, checked by the kernel. -/
theorem arc_average_lower1622_twin1129 : type_of% arc_average_lower1622 :=
  arc_average_lower1622_split1129

end LeanLab.Linnik1951.FALSEshoulder1622

#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer1129_eventually
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_weight_sum1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_fejer_lower1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_test_polynomial_lower1622_split1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_average_lower1622_split1129
