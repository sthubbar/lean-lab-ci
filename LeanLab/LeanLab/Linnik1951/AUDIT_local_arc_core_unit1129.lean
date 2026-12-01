/-
Fable reset burst 2026-11-29, session S17, unit audit of the local core split at the unit
modulus, P0093 pages 159 to 161.

Targets: the leaves local_arc_core_unit_integral1622 of SPLIT_local_arc_core_unit1622 and
local_arc_core_unit1622, local_arc_shoulder1622 of SPLIT_arc_local_expansion1622.

Proved here, with no sorry and no new axiom.
1. The conclusion bodies of local_arc_core_unit_integral1622 and of its parent
   local_arc_core_unit1622 cannot both hold: together they give the body of
   local_arc_core_unit_main1622, which main refutes. No hypothesis is used.
2. Under GRH and MellinBound280 the bodies of local_arc_shoulder1622 and of
   local_arc_core_unit_integral1622 cannot both hold, by the proved wide arc expansion
   and the same refutation. No LEAF is used.
3. Conditional on the one LEAF below, the lower bound of order N over log squared N for
   the core integral at the residual four, all three target bodies are refuted. For the
   core integral leaf and its parent no hypothesis is used. For the shoulder leaf the
   proved wide arc expansion arc_local_expansion1622 is used, under GRH and MellinBound280.

The witness is q equal to one and the residual n equal to four, where the target main term
is the bounded number one over log squared two, while the core integral has true size
about 2 over 1 plus 4 pi squared times N over log squared N by the prime number theorem.
The residual n equal to N is a poor witness for the parent and the shoulder: there the
model difference is close to zero. See notes/fable-20261129/Linnik1951-unitaudit1129.md.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_local_arc_core_unit1622
import LeanLab.Linnik1951.FALSE_local_arc_core_unit_main1622

namespace LeanLab.Linnik1951

/-- At the unit modulus the resolved core sum is the unshifted core integral. Same
statement as the private local_arc_unit_sum1622 of SPLIT_local_arc_core_unit1622. -/
theorem unit_sum_ua1129 (N : ℕ) (q : ℕ) (hq1 : q = 1) (n : ℤ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((a : ℝ) / q + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) =
      ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
  subst hq1
  rw [Finset.range_one]
  simp

/-- At the unit modulus the modulus of the target main term is the modulus of the damped
convolution alone. -/
theorem unit_main_norm_ua1129 (N : ℕ) (q : ℕ) (hq1 : q = 1) (m : ℕ) :
    ‖(((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
        LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m *
        ((Real.exp (-(m : ℝ) / N) * logConvolution1622 m : ℝ) : ℂ)‖ =
      ‖((Real.exp (-(m : ℝ) / N) * logConvolution1622 m : ℝ) : ℂ)‖ := by
  subst hq1
  have hcoef : ‖(((ArithmeticFunction.moebius 1 : ℝ) ^ 2 / ((1 : ℕ).totient : ℝ) ^ 2 : ℝ) : ℂ) *
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum 1 m‖ = 1 := by
    simp [LeanLab.Perelli1996.Ramanujan103.ramanujanSum, LeanLab.Perelli1996.Kernel.e]
  rw [norm_mul, hcoef, one_mul]

/-- The damped convolution at the residual four is at most three. -/
theorem unit_main_four_le_ua1129 (N : ℕ) :
    ‖((Real.exp (-((4 : ℕ) : ℝ) / N) * logConvolution1622 4 : ℝ) : ℂ)‖ ≤ 3 := by
  rw [logConvolution_four1622, Complex.norm_real, Real.norm_eq_abs]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 1 / (Real.log 2 * Real.log 2) ≤ 3 := by
    rw [div_le_iff₀ (mul_pos hl2 hl2)]
    nlinarith [Real.log_two_gt_d9]
  have hl0 : 0 ≤ 1 / (Real.log 2 * Real.log 2) := (div_pos one_pos (mul_pos hl2 hl2)).le
  have he : Real.exp (-((4 : ℕ) : ℝ) / N) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg N))
  have he0 : 0 < Real.exp (-((4 : ℕ) : ℝ) / N) := Real.exp_pos _
  rw [abs_of_nonneg (mul_nonneg he0.le hl0)]
  calc Real.exp (-((4 : ℕ) : ℝ) / N) * (1 / (Real.log 2 * Real.log 2))
      ≤ 1 * 3 := mul_le_mul he hl hl0 zero_le_one
    _ = 3 := by norm_num

/-- The real arithmetic of the audit: a quantity of size N over log squared N beats the
o of N error of the leaves plus the bounded main term, for all large N. -/
theorem contra_ua1129 (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      C * (N : ℝ) * Real.log N ^ 13 *
          (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ))) + 3 <
        c * (N : ℝ) / Real.log N ^ 2 := by
  obtain ⟨M, hM⟩ := false1622_eventually (c / (2 * (C + 3))) (by positivity)
  refine ⟨max M 3, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by linarith
  have hlt := hM N hNM
  have hL1 := false1622_log_ge_one N hN3
  have h7 : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNp _
  have h7le : (N : ℝ) ^ (1 / 7 : ℝ) ≤ N := by
    calc (N : ℝ) ^ (1 / 7 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hs0 : 0 ≤ 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ)) :=
    div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hBN : 1 / (N : ℝ) ≤ 1 / (N : ℝ) ^ (1 / 7 : ℝ) := one_div_le_one_div_of_le h7 h7le
  generalize hB : (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ))) = B
    at hlt ⊢
  have hB1 : 1 / (N : ℝ) ≤ B := by rw [← hB]; linarith
  generalize Real.log (N : ℝ) = L at hlt hL1 ⊢
  have hL0 : 0 < L := by linarith
  have hNB : 1 ≤ (N : ℝ) * B := by
    have := mul_le_mul_of_nonneg_left hB1 hNp.le
    rwa [mul_one_div_cancel hNp.ne'] at this
  have hL215 : L ^ 2 ≤ L ^ 15 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL15 : 0 < L ^ 15 := by positivity
  have h2 : L ^ 2 ≤ (N : ℝ) * (L ^ 15 * B) := by
    calc L ^ 2 ≤ L ^ 15 := hL215
      _ ≤ L ^ 15 * ((N : ℝ) * B) := le_mul_of_one_le_right hL15.le hNB
      _ = (N : ℝ) * (L ^ 15 * B) := by ring
  have hx : (C + 3) * (L ^ 15 * B) < c / 2 := by
    have hC3 : 0 < C + 3 := by linarith
    calc (C + 3) * (L ^ 15 * B) < (C + 3) * (c / (2 * (C + 3))) :=
          mul_lt_mul_of_pos_left hlt hC3
      _ = c / 2 := by field_simp
  rw [lt_div_iff₀ (by positivity)]
  calc (C * (N : ℝ) * L ^ 13 * B + 3) * L ^ 2
      = (N : ℝ) * (C * (L ^ 15 * B)) + 3 * L ^ 2 := by ring
    _ ≤ (N : ℝ) * (C * (L ^ 15 * B)) + 3 * ((N : ℝ) * (L ^ 15 * B)) := by linarith
    _ = (N : ℝ) * ((C + 3) * (L ^ 15 * B)) := by ring
    _ < (N : ℝ) * (c / 2) := mul_lt_mul_of_pos_left hx hNp
    _ < c * (N : ℝ) := by nlinarith

/-- PROVED, no hypothesis. The conclusion bodies of local_arc_core_unit_integral1622 and of
its parent local_arc_core_unit1622 are incompatible: together they bound the damped
convolution by the o of N error, which FALSE_local_arc_core_unit_main1622 refutes at the
residual N. So at least one of the two leaves is false as stated. -/
theorem not_core_unit_integral_and_core_unit1129 : ¬ (
    (∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → q = 1 → ∀ n : ℤ,
        (4 : ℤ) ≤ n →
        n ≤ N →
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 *
            (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → q = 1 → ∀ n : ℤ,
        (4 : ℤ) ≤ n →
        n ≤ N →
        ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) - ((((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat * ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))))) := by
  rintro ⟨⟨c1, hc1, N1, h1⟩, ⟨c2, hc2, N2, h2⟩⟩
  apply not_local_arc_core_unit_main1622_body
  refine ⟨c1 + c2, by linarith, max N1 N2, ?_⟩
  intro N hN q hq hqQ hq1 n hn4 hnN
  have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : N2 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hA := h1 N hN1 q hq hqQ hq1 n hn4 hnN
  have hB := h2 N hN2 q hq hqQ hq1 n hn4 hnN
  rw [unit_sum_ua1129 N q hq1 n] at hB
  have hX := unit_main_norm_ua1129 N q hq1 n.toNat
  have key : ∀ (I X : ℂ), ‖X‖ ≤ ‖I - X‖ + ‖I‖ := fun I X => by
    have := norm_sub_norm_le X I
    rw [norm_sub_rev] at this
    linarith
  have hk := key _ _ |>.trans (add_le_add hB hA)
  rw [hX] at hk
  refine le_trans hk (le_of_eq ?_)
  ring

/-- LEAF: the core integral at the unit modulus and the residual four has the true order N
over log squared N. By the prime number theorem and partial summation the prime series on
the interval of length two over N around the origin is N over log N times 1 over
1 plus 2 pi i N z, up to o of N over log N, so the integral of its square is 2 over
1 plus 4 pi squared times N over log squared N, up to o of that. P0093 page 160 display 5.5
and page 161 equations 6.1 to 6.3 read on the core in place of the whole arc. No GRH is
needed. Class HARD. -/
theorem unit_core_lower1129 :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  sorry

/-- The unit modulus is at most N to the one tenth. -/
theorem one_le_tenth_ua1129 (N : ℕ) (hN : 1 ≤ N) :
    ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- The square root of the scale at the unit modulus. -/
theorem sqrt_one_ua1129 (x : ℝ) : Real.sqrt (((1 : ℕ) : ℝ) * x) = Real.sqrt x := by
  rw [Nat.cast_one, one_mul]

/-- FALSE given the LEAF. The conclusion body of local_arc_core_unit_integral1622, verbatim,
is refuted by the lower bound at the residual four. No GRH is used. -/
theorem not_local_arc_core_unit_integral1622_body_of_lower1129
    (hL : type_of% @unit_core_lower1129) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → q = 1 → ∀ n : ℤ,
        (4 : ℤ) ≤ n →
        n ≤ N →
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 *
            (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨c0, hc0, N0', hlow⟩ := hL
  obtain ⟨M, hM⟩ := contra_ua1129 c0 c hc0 hc
  set N := max (max N0 N0') (max M 4) + 1 with hNdef
  have hN0 : N0 < N := by omega
  have hN0' : N0' < N := by omega
  have hNM : M ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hle := h N hN0 1 le_rfl (one_le_tenth_ua1129 N (by omega)) rfl (4 : ℤ) le_rfl
    (by exact_mod_cast hN4)
  rw [sqrt_one_ua1129] at hle
  have hlo := hlow N hN0'
  have hcon := hM N hNM
  linarith

/-- FALSE given the LEAF. The conclusion body of the parent local_arc_core_unit1622,
verbatim, is refuted at the residual four: the main term there is at most three, while the
core integral is of order N over log squared N. No GRH is used. -/
theorem not_local_arc_core_unit1622_body_of_lower1129
    (hL : type_of% @unit_core_lower1129) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → q = 1 → ∀ n : ℤ,
        (4 : ℤ) ≤ n →
        n ≤ N →
        ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) - ((((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat * ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨c0, hc0, N0', hlow⟩ := hL
  obtain ⟨M, hM⟩ := contra_ua1129 c0 c hc0 hc
  set N := max (max N0 N0') (max M 4) + 1 with hNdef
  have hN0 : N0 < N := by omega
  have hN0' : N0' < N := by omega
  have hNM : M ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hle := h N hN0 1 le_rfl (one_le_tenth_ua1129 N (by omega)) rfl (4 : ℤ) le_rfl
    (by exact_mod_cast hN4)
  rw [sqrt_one_ua1129, unit_sum_ua1129 N 1 rfl (4 : ℤ)] at hle
  have hX := unit_main_norm_ua1129 N 1 rfl (4 : ℤ).toNat
  have h4 : (4 : ℤ).toNat = 4 := rfl
  have hX3 := unit_main_four_le_ua1129 N
  rw [← h4] at hX3
  rw [← hX] at hX3
  have key : ∀ (I X : ℂ), ‖I‖ ≤ ‖I - X‖ + ‖X‖ := fun I X => by
    have := norm_sub_norm_le I X
    linarith
  have hk := (key _ _).trans (add_le_add hle hX3)
  have hlo := hlow N hN0'
  have hcon := hM N hNM
  linarith

/-- FALSE given the LEAF, under GRH and MellinBound280. The conclusion body of
local_arc_shoulder1622, verbatim, is refuted at the unit modulus and the residual four: the
proved wide arc expansion arc_local_expansion1622 puts the wide arc integral within the
error of a main term of size at most three, so the shoulder body would make the core
integral o of N, against the lower bound. -/
theorem not_local_arc_shoulder1622_body_of_lower1129
    (hL : type_of% @unit_core_lower1129)
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ,
        n ≤ N →
        ‖localArc1622 N q n - (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨c0, hc0, N0', hlow⟩ := hL
  obtain ⟨B, hB, N0'', hP⟩ := arc_local_expansion1622 hG hM
  unfold LocalExpansion1622 at hP
  obtain ⟨M, hMM⟩ := contra_ua1129 c0 (c + B) hc0 (by linarith)
  set N := max (max N0 N0') (max M (max N0'' 4)) + 1 with hNdef
  have hN0 : N0 < N := by omega
  have hN0' : N0' < N := by omega
  have hN0'' : N0'' < N := by omega
  have hNM : M ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hle := h N hN0 1 le_rfl (one_le_tenth_ua1129 N (by omega)) (4 : ℤ)
    (by exact_mod_cast hN4)
  rw [sqrt_one_ua1129, unit_sum_ua1129 N 1 rfl (4 : ℤ)] at hle
  have hW := hP N hN0'' 1 le_rfl (one_le_tenth_ua1129 N (by omega)) (4 : ℤ)
    (by exact_mod_cast hN4)
  rw [sqrt_one_ua1129] at hW
  have hX := unit_main_norm_ua1129 N 1 rfl (4 : ℤ).toNat
  have h4 : (4 : ℤ).toNat = 4 := rfl
  have hX3 := unit_main_four_le_ua1129 N
  rw [← h4] at hX3
  rw [← hX] at hX3
  have key : ∀ (W I X : ℂ), ‖I‖ ≤ ‖W - I‖ + ‖W - X‖ + ‖X‖ := fun W I X => by
    have e : I = (W - X) - (W - I) + X := by ring
    have h1 := norm_add_le ((W - X) - (W - I)) X
    have h2 := norm_sub_le (W - X) (W - I)
    rw [← e] at h1
    linarith
  have hk := (key _ _ _).trans (add_le_add (add_le_add hle hW) hX3)
  have hlo := hlow N hN0'
  have hcon := hMM N hNM
  have hring : (c + B) * (N : ℝ) * Real.log N ^ 13 *
      (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ))) =
      c * (N : ℝ) * Real.log N ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ))) +
      B * (N : ℝ) * Real.log N ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ))) := by ring
  linarith

/-- The leaf local_arc_core_unit_integral1622, as stated, is incompatible with the LEAF
under its own hypotheses. Its type is read with type_of%, which confirms that the negated
Prop above is the leaf conclusion. -/
theorem local_arc_core_unit_integral1622_false_of_lower1129
    (hL : type_of% @unit_core_lower1129) (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ (type_of% @local_arc_core_unit_integral1622) :=
  fun h => not_local_arc_core_unit_integral1622_body_of_lower1129 hL (h hG hM)

/-- The leaf local_arc_core_unit1622, as stated, is incompatible with the LEAF under its
own hypotheses. -/
theorem local_arc_core_unit1622_false_of_lower1129
    (hL : type_of% @unit_core_lower1129) (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ (type_of% @local_arc_core_unit1622) :=
  fun h => not_local_arc_core_unit1622_body_of_lower1129 hL (h hG hM)

/-- The leaf local_arc_shoulder1622, as stated, is incompatible with the LEAF under its
own hypotheses. -/
theorem local_arc_shoulder1622_false_of_lower1129
    (hL : type_of% @unit_core_lower1129) (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ (type_of% @local_arc_shoulder1622) :=
  fun h => not_local_arc_shoulder1622_body_of_lower1129 hL hG hM (h hG hM)

/-- The two leaves local_arc_core_unit_integral1622 and local_arc_core_unit1622, as stated,
cannot both hold under their hypotheses. No LEAF is used. -/
theorem core_unit_integral_and_core_unit_incompatible1129
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ ((type_of% @local_arc_core_unit_integral1622) ∧ (type_of% @local_arc_core_unit1622)) :=
  fun h => not_core_unit_integral_and_core_unit1129 ⟨h.1 hG hM, h.2 hG hM⟩

/-- PROVED under GRH and MellinBound280, with no LEAF. The conclusion bodies of
local_arc_shoulder1622 and of local_arc_core_unit_integral1622 are incompatible: with the
proved wide arc expansion arc_local_expansion1622 at the unit modulus they bound the damped
convolution by the o of N error, which FALSE_local_arc_core_unit_main1622 refutes at the
residual N. So under GRH at least one of these two leaves is false as stated. -/
theorem not_shoulder_and_core_unit_integral1129
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) : ¬ (
    (∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ,
        n ≤ N →
        ‖localArc1622 N q n - (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → q = 1 → ∀ n : ℤ,
        (4 : ℤ) ≤ n →
        n ≤ N →
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 *
            (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))))) := by
  rintro ⟨⟨c1, hc1, N1, h1⟩, ⟨c2, hc2, N2, h2⟩⟩
  obtain ⟨B, hB, N3, hP⟩ := arc_local_expansion1622 hG hM
  unfold LocalExpansion1622 at hP
  apply not_local_arc_core_unit_main1622_body
  refine ⟨c1 + c2 + B, by linarith, max N1 (max N2 N3), ?_⟩
  intro N hN q hq hqQ hq1 n hn4 hnN
  simp only [max_lt_iff] at hN
  obtain ⟨hN1, hN2, hN3⟩ := hN
  have hS := h1 N hN1 q hq hqQ n hnN
  rw [unit_sum_ua1129 N q hq1 n] at hS
  have hI := h2 N hN2 q hq hqQ hq1 n hn4 hnN
  have hW := hP N hN3 q hq hqQ n hnN
  have hX := unit_main_norm_ua1129 N q hq1 n.toNat
  have key : ∀ (W I X : ℂ), ‖X‖ ≤ ‖W - I‖ + ‖I‖ + ‖W - X‖ := fun W I X => by
    have e : X = (W - I) + I - (W - X) := by ring
    have h1 := norm_sub_le ((W - I) + I) (W - X)
    have h2 := norm_add_le (W - I) I
    rw [← e] at h1
    linarith
  have hk := (key _ _ _).trans (add_le_add (add_le_add hS hI) hW)
  rw [hX] at hk
  refine le_trans hk (le_of_eq ?_)
  ring

/-- The two leaves local_arc_shoulder1622 and local_arc_core_unit_integral1622, as stated,
cannot both hold under their hypotheses. No LEAF is used. -/
theorem shoulder_and_core_unit_integral_incompatible1129
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ ((type_of% @local_arc_shoulder1622) ∧ (type_of% @local_arc_core_unit_integral1622)) :=
  fun h => not_shoulder_and_core_unit_integral1129 hG hM ⟨h.1 hG hM, h.2 hG hM⟩

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.not_core_unit_integral_and_core_unit1129
#print axioms LeanLab.Linnik1951.core_unit_integral_and_core_unit_incompatible1129
#print axioms LeanLab.Linnik1951.not_shoulder_and_core_unit_integral1129
#print axioms LeanLab.Linnik1951.shoulder_and_core_unit_integral_incompatible1129
#print axioms LeanLab.Linnik1951.not_local_arc_core_unit_integral1622_body_of_lower1129
#print axioms LeanLab.Linnik1951.not_local_arc_core_unit1622_body_of_lower1129
#print axioms LeanLab.Linnik1951.not_local_arc_shoulder1622_body_of_lower1129
#print axioms LeanLab.Linnik1951.local_arc_core_unit_integral1622_false_of_lower1129
#print axioms LeanLab.Linnik1951.local_arc_core_unit1622_false_of_lower1129
#print axioms LeanLab.Linnik1951.local_arc_shoulder1622_false_of_lower1129
#print axioms LeanLab.Linnik1951.unit_core_lower1129
