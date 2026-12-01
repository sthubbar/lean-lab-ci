/-
FALSE_local_arc_shoulder1622_arc_mean_value_closed1129. AI wrote the Lean code.
Binary Goldbach is open.

The refutation of the LEAF local_arc_shoulder1622_arc_mean_value of
SPLIT_local_arc_shoulder1622.lean, the shoulder step of P0093 pages 159 to 161, with no
open step left. No existing file is changed.

FALSE_local_arc_shoulder1622_arc_mean_value.lean refuted the conclusion of that leaf from
the lower bound LEAF arc_average_lower1622. FALSE_arc_average_lower1622_steps.lean reduced
that to the LEAF arc_test_polynomial_lower1622, and
SPLIT_arc_test_polynomial_lower1622_fejer1129.lean reduced that to the two LEAFs
fejer_circle_energy1129 and fejer_off_arc_tail1129. Both are now proved, in
PROVED_fejer_circle_energy1129.lean and PROVED_fejer_off_arc_tail1129.lean. This file
repeats the two assemblies with the proved twins in place of the LEAFs, so that nothing
here depends on an open step:

1. arc_fejer_lower_proved1129, the arc lower bound for the plain Fejer weights.
2. arc_test_polynomial_lower1622_proved1129 and arc_average_lower1622_proved1129, typed
   by type_of% of the two lower bound LEAFs.
3. not_local_arc_shoulder1622_arc_mean_value_proved1129, typed by type_of% of the
   conditional refutation: the conclusion of the shoulder leaf fails. At modulus 1 a
   Fejer average of the arc integrals is at least of order N over log^4 N, while the
   leaf bound is of order N^{13/14} times log^13 N.
4. local_arc_shoulder1622_arc_mean_value_false1129: the leaf as stated, read by type_of%
   after importing its file, implies that GRH and the Mellin bound hypothesis do not
   both hold. The conclusion of the leaf does not mention either hypothesis, so the leaf
   is FALSE under its own hypotheses.
-/
import LeanLab.Linnik1951.PROVED_fejer_off_arc_tail1129
import LeanLab.Linnik1951.SPLIT_local_arc_shoulder1622

namespace LeanLab.Linnik1951.FALSEshoulder1622

open Filter LeanLab.Linnik1951
open scoped Topology

/-- The plain Fejer test polynomial of degree N gives the arc lower bound. Same statement
and proof as arc_fejer_lower1129, with the proved twins of the circle energy and off arc
LEAFs. Refutation route for the shoulder step of P0093 pages 159 to 161 at modulus 1. -/
theorem arc_fejer_lower_proved1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ))) * (N : ℝ) /
          Real.log N ^ 4 ≤
        ‖∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨κ, hκ, hcirc⟩ := fejer_circle_energy_proved1129
  refine ⟨κ / 6, by positivity, ?_⟩
  filter_upwards [hcirc, fejer_off_arc_tail_proved1129, fejer1129_eventually (2 / κ) (by positivity),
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

/-- The LEAF arc_test_polynomial_lower1622 of FALSE_arc_average_lower1622_steps.lean,
proved with the plain Fejer weights of degree N. Typed by type_of% of the leaf. -/
theorem arc_test_polynomial_lower1622_proved1129 : type_of% arc_test_polynomial_lower1622 := by
  obtain ⟨κ, hκ, hev⟩ := arc_fejer_lower_proved1129
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun n : ℤ => 1 - |(n : ℝ)| / (N : ℝ), ?_, ?_, hN⟩
  · intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).2, (fejer_weight_bounds1129 N hN1 n hn).1⟩
  · exact (fejer_weight_sum1129 N hN1).1

/-- The LEAF arc_average_lower1622 of FALSE_local_arc_shoulder1622_arc_mean_value.lean,
proved from the test polynomial bound and the pairing arc_pairing1622. Typed by type_of%
of the leaf. -/
theorem arc_average_lower1622_proved1129 : type_of% arc_average_lower1622 := by
  obtain ⟨κ, hκ, hev⟩ := arc_test_polynomial_lower1622_proved1129
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  obtain ⟨s, h, hs, hpos, hge⟩ := hN
  refine ⟨s, h, hs, hpos, ?_⟩
  rw [arc_pairing1622 N hN1 s h]
  exact hge

/-- The conclusion of the LEAF local_arc_shoulder1622_arc_mean_value, the shoulder step
of P0093 pages 159 to 161, fails. Same statement and proof as
not_local_arc_shoulder1622_arc_mean_value, with the proved lower bound in place of the
LEAF arc_average_lower1622. -/
theorem not_local_arc_shoulder1622_arc_mean_value_proved1129 : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ,
        n ≤ N →
        ‖localArc1622 N q n‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, hb⟩
  obtain ⟨κ, hκ, hev⟩ := arc_average_lower1622_proved1129
  obtain ⟨N, ⟨hlow, hN0⟩, hfin, hσ1, hN1⟩ :=
    ((hev.and (eventually_gt_atTop N0)).and
      (eventual_facts17 (2 * c / κ) (by positivity))).exists
  obtain ⟨s, h, hs, hpos, hge⟩ := hlow
  set ℓ := Real.log N with hℓ
  set σ := (N : ℝ) ^ (1 / 14 : ℝ) with hσ
  have hNr : (0 : ℝ) < N := by linarith
  have hℓ0 : 0 < ℓ := Real.log_pos hN1
  have hσpos : 0 < σ := by linarith
  have hq : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow hN1.le (by norm_num)
  set B := c * (N : ℝ) * Real.log N ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))
    with hB
  have hterm : ∀ n ∈ s, ‖((h n : ℝ) : ℂ) * localArc1622 N 1 n‖ ≤ h n * B := by
    intro n hn
    obtain ⟨hnN, hh⟩ := hs n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hb N hN0 1 le_rfl hq n hnN) hh
  have hup : ‖∑ n ∈ s, ((h n : ℝ) : ℂ) * localArc1622 N 1 n‖ ≤ (∑ n ∈ s, h n) * B := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_mul]
  have hB2 : B ≤ 2 * c * (N : ℝ) * ℓ ^ 13 / σ := shoulder_bound_q1_le c hc N hN1
  have hchain : κ * (∑ n ∈ s, h n) * (N : ℝ) / ℓ ^ 4 ≤
      (∑ n ∈ s, h n) * (2 * c * (N : ℝ) * ℓ ^ 13 / σ) :=
    hge.trans (hup.trans (mul_le_mul_of_nonneg_left hB2 hpos.le))
  have hℓ4 : 0 < ℓ ^ 4 := by positivity
  rw [div_le_iff₀ hℓ4] at hchain
  have hkey : κ * σ ≤ 2 * c * ℓ ^ 17 := by
    have e1 : (∑ n ∈ s, h n) * (2 * c * (N : ℝ) * ℓ ^ 13 / σ) * ℓ ^ 4 =
        ((∑ n ∈ s, h n) * (N : ℝ)) * (2 * c * ℓ ^ 17) / σ := by
      field_simp
    rw [e1, le_div_iff₀ hσpos] at hchain
    have hSN : 0 < (∑ n ∈ s, h n) * (N : ℝ) := mul_pos hpos hNr
    have e2 : κ * (∑ n ∈ s, h n) * (N : ℝ) * σ = ((∑ n ∈ s, h n) * (N : ℝ)) * (κ * σ) := by
      ring
    rw [e2] at hchain
    exact le_of_mul_le_mul_left hchain hSN
  have hfin' : 2 * c / κ * ℓ ^ 17 < σ := hfin
  rw [div_mul_eq_mul_div, div_lt_iff₀ hκ] at hfin'
  linarith

/-- The second refutation has the type of the conditional one, checked by the kernel. -/
theorem not_local_arc_shoulder1622_arc_mean_value_twin1129 :
    type_of% not_local_arc_shoulder1622_arc_mean_value :=
  not_local_arc_shoulder1622_arc_mean_value_proved1129

/-- FALSE: the LEAF local_arc_shoulder1622_arc_mean_value of
SPLIT_local_arc_shoulder1622.lean, the shoulder step of P0093 pages 159 to 161, as stated
implies that GRH and the Mellin bound hypothesis do not both hold. The leaf is read by
type_of% after importing its file. -/
theorem local_arc_shoulder1622_arc_mean_value_false1129
    (hleaf : type_of% LeanLab.Linnik1951.local_arc_shoulder1622_arc_mean_value) :
    ¬ (LeanLab.DERZ1997.GRH ∧ MellinBound280) := by
  rintro ⟨hG, hM⟩
  exact not_local_arc_shoulder1622_arc_mean_value_proved1129 (hleaf hG hM)

end LeanLab.Linnik1951.FALSEshoulder1622

#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_fejer_lower_proved1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_test_polynomial_lower1622_proved1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_average_lower1622_proved1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.not_local_arc_shoulder1622_arc_mean_value_proved1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.not_local_arc_shoulder1622_arc_mean_value_twin1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.local_arc_shoulder1622_arc_mean_value_false1129
