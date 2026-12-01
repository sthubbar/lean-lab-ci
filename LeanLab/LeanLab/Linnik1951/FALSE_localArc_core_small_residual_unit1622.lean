/-
FALSE_localArc_core_small_residual_unit1622. AI wrote the Lean code. Binary Goldbach is open.

Fable reset burst 2026-11-29, session S17, unit sweepA. Split of a refutation, conditional
on one lower bound LEAF. Two open leaves of the local core family of U-1622 are suspected
false:

* localArc_core_small_residual_unit1622 of SPLIT_local_arc_small_residual1622.lean,
* local_arc_shoulder1622_core_sum_mean_value of SPLIT_local_arc_shoulder1622.lean.

At the unit modulus and the residual zero both bound the same quantity, the integral of the
square of the damped prime series over the core of half width one over N around the origin,
by a constant times N^(13/14) times log^13 N. The source, P0093 page 160 display 6.1 and
page 161 displays 6.2 and 6.3, integrates the principal square over the whole arc and never
over that core. By the prime number theorem the prime series on the core is N over log N
times 1 over 1 plus 2 pi i N z up to a smaller term, so the core integral of its square is
2 over 1 plus 4 pi squared times N over log squared N: far above the claimed bound. An
exact evaluation by FFT gives 0.112, 0.094 and 0.084 times N over log squared N at
N equal to 10^4, 10^5 and 10^6, see notes/fable-20261129/Linnik1951-sweepA1129.md.

Proved here, free of open steps:
1. unit_sum_sw1129: at the unit modulus the resolved core sum is the unshifted integral.
2. core_exceeds_sw1129: a lower bound of order N over log squared N for the core integral
   at any fixed residual beats the unit modulus error size for some large N.
3. Both conclusion bodies, copied verbatim, are refuted from such a lower bound at any
   residual at most three; the core sum body also from one at any residual at all, which
   covers the residual four of the LEAF unit_core_lower1129 of the branch unitaudit1129.
4. With the two leaf files imported, the leaf statements themselves give False from the
   LEAF, so the kernel certifies that the refuted bodies are the bodies of the leaves.

Open: the LEAF unit_core_zero_lower1129, the lower bound at the residual zero. Until it is
proved the two leaves are QUESTIONS, expected false, and not FINDINGS.
-/
import LeanLab.Linnik1951.SPLIT_local_arc_small_residual1622
import LeanLab.Linnik1951.SPLIT_local_arc_shoulder1622
import LeanLab.Linnik1951.FALSE_local_arc_shoulder1622_arc_mean_value

namespace LeanLab.Linnik1951

open Filter

/-- At the unit modulus the resolved core sum over the reduced residues is the unshifted
core integral: the only reduced residue is zero. -/
theorem unit_sum_sw1129 (N q : ℕ) (hq1 : q = 1) (n : ℤ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) =
      ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
  subst hq1
  have hf : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by
    ext a
    simp
  rw [hf, Finset.sum_singleton]
  simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add]

/-- LEAF: the core integral at the unit modulus and the residual zero has the order N over
log squared N. P0093 page 160 display 6.1 and page 161 displays 6.2 and 6.3, read on the
core of half width one over N in place of the whole arc: by the prime number theorem with
partial summation the prime series on the core is N over log N times 1 over 1 plus
2 pi i N z up to o of N over log N, and the integral of the square of that model over the
core is 2 over 1 plus 4 pi squared times N over log squared N. No GRH is needed.
Class HARD. -/
theorem unit_core_zero_lower1129 :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  sorry

/-- A lower bound of order N over log squared N for the core integral at a fixed residual
exceeds the error size of the local expansion at the unit modulus for some N beyond any
threshold, with the residual at most N. Pure size comparison: N^(1/14) beats log^17 N. -/
theorem core_exceeds_sw1129 (n0 : ℤ)
    (hlow : ∃ c0 : ℝ, 0 < c0 ∧ ∃ N1 : ℕ, ∀ N : ℕ, N1 < N →
      c0 * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n0 : ℝ) * z : ℝ) : ℂ) * Complex.I))‖)
    (c : ℝ) (hc : 0 < c) (N0 : ℕ) :
    ∃ N : ℕ, N0 < N ∧ n0 ≤ (N : ℤ) ∧ (1 : ℝ) < (N : ℝ) ∧
      c * (N : ℝ) * Real.log N ^ 13 *
          (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
            1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) <
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n0 : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  obtain ⟨c0, hc0, N1, hl⟩ := hlow
  obtain ⟨N, ⟨⟨hfacts, hN0⟩, hN1⟩, hbig⟩ :=
    ((((FALSEshoulder1622.eventual_facts17 (2 * c / c0) (by positivity)).and
      (eventually_gt_atTop N0)).and (eventually_gt_atTop N1)).and
        (eventually_ge_atTop (max 3 n0.toNat))).exists
  obtain ⟨hfin, hσ1, hNgt1⟩ := hfacts
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hbig
  have hn0 : n0 ≤ (N : ℤ) := by
    have h := le_trans (le_max_right 3 n0.toNat) hbig
    omega
  refine ⟨N, hN0, hn0, hNgt1, ?_⟩
  have hlo := hl N hN1
  have hB := FALSEshoulder1622.shoulder_bound_q1_le c hc N hNgt1
  refine lt_of_le_of_lt hB (lt_of_lt_of_le ?_ hlo)
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hℓ1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNr]
    have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have he := Real.exp_one_lt_d9
    linarith
  have hσpos : (0 : ℝ) < (N : ℝ) ^ (1 / 14 : ℝ) := by linarith
  have hℓ2 : (0 : ℝ) < Real.log (N : ℝ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hσpos hℓ2]
  have h2 : 2 * c / c0 * Real.log (N : ℝ) ^ 17 < (N : ℝ) ^ (1 / 14 : ℝ) := hfin
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc0] at h2
  have h3 : Real.log (N : ℝ) ^ 15 ≤ Real.log (N : ℝ) ^ 17 :=
    pow_le_pow_right₀ hℓ1 (by norm_num)
  have h4 : (N : ℝ) * (2 * c * Real.log (N : ℝ) ^ 15) ≤
      (N : ℝ) * (2 * c * Real.log (N : ℝ) ^ 17) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hNr.le
  have h5 : (N : ℝ) * (2 * c * Real.log (N : ℝ) ^ 17) <
      (N : ℝ) * ((N : ℝ) ^ (1 / 14 : ℝ) * c0) := mul_lt_mul_of_pos_left h2 hNr
  have e : 2 * c * (N : ℝ) * Real.log (N : ℝ) ^ 13 * Real.log (N : ℝ) ^ 2 =
      (N : ℝ) * (2 * c * Real.log (N : ℝ) ^ 15) := by ring
  have e2 : c0 * (N : ℝ) * (N : ℝ) ^ (1 / 14 : ℝ) =
      (N : ℝ) * ((N : ℝ) ^ (1 / 14 : ℝ) * c0) := by ring
  rw [e, e2]
  linarith

/-- The unit modulus is at most N to the one tenth for N above one. -/
theorem one_le_tenth_sw1129 (N : ℕ) (hN : (1 : ℝ) < (N : ℝ)) :
    ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
  rw [Nat.cast_one]
  exact Real.one_le_rpow hN.le (by norm_num)

/-- FALSE given a lower bound. The conclusion body of
local_arc_shoulder1622_core_sum_mean_value, copied verbatim, is refuted by a lower bound of
order N over log squared N for the core integral at any one residual. No GRH is used. -/
theorem not_core_sum_mean_value_body_of_lower_sw1129 (n0 : ℤ)
    (hlow : ∃ c0 : ℝ, 0 < c0 ∧ ∃ N1 : ℕ, ∀ N : ℕ, N1 < N →
      c0 * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n0 : ℝ) * z : ℝ) : ℂ) * Complex.I))‖) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ,
        n ≤ N →
        ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨N, hN0, hn0, hN1, hbig⟩ := core_exceeds_sw1129 n0 hlow c hc N0
  have hle := h N hN0 1 le_rfl (one_le_tenth_sw1129 N hN1) n0 hn0
  rw [unit_sum_sw1129 N 1 rfl n0] at hle
  linarith

/-- FALSE given a lower bound. The conclusion body of localArc_core_small_residual_unit1622,
copied verbatim, is refuted by a lower bound of order N over log squared N for the core
integral at any one residual at most three, where the target main term vanishes. No GRH is
used. -/
theorem not_core_small_residual_unit_body_of_lower_sw1129 (n0 : ℤ) (hn3 : n0 ≤ 3)
    (hlow : ∃ c0 : ℝ, 0 < c0 ∧ ∃ N1 : ℕ, ∀ N : ℕ, N1 < N →
      c0 * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n0 : ℝ) * z : ℝ) : ℂ) * Complex.I))‖) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → q = 1 → ∀ n : ℤ,
        n ≤ 3 →
        n ≤ N →
        ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) - (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat * ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ)‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨N, hN0, hn0, hN1, hbig⟩ := core_exceeds_sw1129 n0 hlow c hc N0
  have hle := h N hN0 1 le_rfl (one_le_tenth_sw1129 N hN1) rfl n0 hn3 hn0
  rw [smallResidual_convolution_empty1622 (show n0.toNat ≤ 3 by omega)] at hle
  simp only [mul_zero, Complex.ofReal_zero, sub_zero] at hle
  rw [unit_sum_sw1129 N 1 rfl n0] at hle
  linarith

/-- The leaf local_arc_shoulder1622_core_sum_mean_value itself gives False from the LEAF,
for any proofs of its two hypotheses. The leaf is used as imported, so the kernel checks
that the refuted body is the body of the leaf. -/
theorem core_sum_mean_value_false_of_lower_sw1129 (hG : LeanLab.DERZ1997.GRH)
    (hM : MellinBound280) (hL : type_of% @unit_core_zero_lower1129) : False :=
  not_core_sum_mean_value_body_of_lower_sw1129 0 hL
    (local_arc_shoulder1622_core_sum_mean_value hG hM)

/-- The leaf localArc_core_small_residual_unit1622 itself gives False from the LEAF, for
any proofs of its two hypotheses. -/
theorem core_small_residual_unit_false_of_lower_sw1129 (hG : LeanLab.DERZ1997.GRH)
    (hM : MellinBound280) (hL : type_of% @unit_core_zero_lower1129) : False :=
  not_core_small_residual_unit_body_of_lower_sw1129 0 (by norm_num) hL
    (localArc_core_small_residual_unit1622 hG hM)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.unit_sum_sw1129
#print axioms LeanLab.Linnik1951.core_exceeds_sw1129
#print axioms LeanLab.Linnik1951.not_core_sum_mean_value_body_of_lower_sw1129
#print axioms LeanLab.Linnik1951.not_core_small_residual_unit_body_of_lower_sw1129
#print axioms LeanLab.Linnik1951.core_sum_mean_value_false_of_lower_sw1129
#print axioms LeanLab.Linnik1951.core_small_residual_unit_false_of_lower_sw1129
