/-
Unit sweepB1129, burst fable-20261129, session S17. Proved twin of the leaf
doubled_system_expansion435 of Decomp435b, P0093 page 166 equation 9.1.

The scan of page 166 prints the main term of 9.1 with the square of the totient. The
leaf uses the first power, which is what equation 9.3 uses and what is true for the
whole system F_q. The split of the leaf in SPLIT_doubled_system_expansion435 is dead,
because its child doubled_system_characters435 is false. Here the leaf statement is
proved directly from four proved inputs: the character chain with the Gauss sum factor
q, doubled_system_characters487; the Parseval bound principal_parseval_b1122 with the
Chebyshev bound prime_damped_chebyshev_b1122 for the principal character, which gives
N over ln N; the general radius Mellin twin mellin_radius1622_twin_sweepB1129 for the
nonprincipal characters; and at q equal to 1 the full mean square of the prime series.
The result depends on GRH alone.
No existing statement or file is changed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp487c
import LeanLab.Linnik1951.Burst1122RouteWiring
import LeanLab.Linnik1951.MixedSupply696
import LeanLab.Linnik1951.Twin_outer_mellin357_sweepB1129

namespace LeanLab.Linnik1951

open MeasureTheory Filter Finset

/-- P0093 page 159, the trivial estimate before equation 5.3. The square mass of the
principal character series on a symmetric interval of radius at most one half is at
most its full period square mass, written with the prime series whose prime divisors
of the modulus are removed. -/
theorem principal_local_le_full_sweepB1129 (N q : ℕ) [NeZero q] (hN : 1 ≤ N) (r : ℝ)
    (hr : 0 ≤ r) (hrh : r ≤ 1 / 2) :
    (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      ∫ z in (0 : ℝ)..1, ‖principalPrime520 N q z‖ ^ 2 := by
  have hc := (continuous_character_prime357 (1 : DirichletCharacter ℂ q) N hN).norm.pow 2
  have hp : Function.Periodic
      (fun α => ‖characterPrime280 (1 : DirichletCharacter ℂ q) N α‖ ^ 2) 1 :=
    (character_periodic442 (1 : DirichletCharacter ℂ q) N).comp (fun z => ‖z‖ ^ 2)
  have hi := intervalIntegral.integral_mono_interval (μ := volume)
    (show -(1 / 2 : ℝ) ≤ -r by linarith) (show -r ≤ r by linarith) hrh
    (Filter.Eventually.of_forall
      (fun α => sq_nonneg ‖characterPrime280 (1 : DirichletCharacter ℂ q) N α‖))
    (hc.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2))
  have he := hp.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num only at he
  simp_rw [principal_character696 N q hN]
  exact hi.trans he.le

/-- Absorption of two nonnegative terms into one constant times a sum of three
nonnegative terms. Elementary real algebra used at the end of the twin below. -/
theorem absorb_three_sweepB1129 (a b K T U V : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : a ≤ K) (hb : b ≤ K) (hK : 0 ≤ K) : a * T + b * U ≤ K * (T + (U + V)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hT, mul_nonneg (sub_nonneg.mpr hb) hU,
    mul_nonneg hK hV]

set_option maxHeartbeats 1600000 in
/-- P0093 page 166 equation 9.1, with the first power of the totient as used in
equation 9.3. Twin of the leaf doubled_system_expansion435 of Decomp435b, statement
character for character. Depends on GRH only. -/
theorem doubled_system_expansion435_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        (∫ α in arcSystem111 q ((N : ℝ) ^ (1 / 7 : ℝ)) ∩ Set.Icc 0 1,
          ‖primeFourier111 N α‖ ^ 2) ≤
          C * ((N : ℝ) / q.totient / Real.log N +
            (N : ℝ) * Real.log N ^ 13 *
              (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
                2 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  classical
  obtain ⟨B, hB, hchar⟩ := doubled_system_characters487
  obtain ⟨Cc, hCc, Nc, hch⟩ := prime_damped_chebyshev_b1122
  obtain ⟨X, hX, Nx, hmel⟩ := mellin_radius1622_twin_sweepB1129 hG
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp 1)
  have hBP : 0 ≤ B * Cc := by positivity
  have hBX : 0 ≤ B * X := by positivity
  refine ⟨B * Cc + 2 * B * X + 2 * B + Cc, by positivity,
    max 1 (max Nx (max Nc (max L (2 ^ 21)))), ?_⟩
  intro N hN q hq1 hqτ
  simp only [max_lt_iff] at hN
  obtain ⟨h1N, hxN, hcN, hLN, hbig⟩ := hN
  have hN1 : 1 ≤ N := h1N.le
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl1 : 1 ≤ Real.log N := by
    have hLR : (L : ℝ) < N := by exact_mod_cast hLN
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hL.trans hLR).le
  have hl0 : 0 < Real.log N := by linarith
  set τ : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hτ
  have hτpos : 0 < τ := by positivity
  have hτ4 : 4 ≤ τ := by
    have hbigr : ((2 : ℝ) ^ 21) ≤ N := by exact_mod_cast hbig.le
    have h7 : ((2 : ℝ) ^ 21) ^ (1 / 7 : ℝ) ≤ τ :=
      Real.rpow_le_rpow (by positivity) hbigr (by norm_num)
    have he : ((2 : ℝ) ^ 21) ^ (1 / 7 : ℝ) = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htot : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have htotR : (0 : ℝ) < q.totient := by exact_mod_cast htot
  have hfull : ∀ m : ℕ, ∫ z in (0 : ℝ)..1, ‖principalPrime520 N m z‖ ^ 2 ≤
      Cc * (N : ℝ) / Real.log N := fun m =>
    (principal_parseval_b1122 N m hN1).trans (hch N hcN)
  have hT : 0 ≤ (N : ℝ) / q.totient / Real.log N := by positivity
  have hU : 0 ≤ (N : ℝ) * Real.log N ^ 13 * (1 / τ) := by positivity
  have hV : 0 ≤ (N : ℝ) * Real.log N ^ 13 * (2 / Real.sqrt ((q : ℝ) * τ)) := by positivity
  have hsplit : (N : ℝ) * Real.log N ^ 13 * (1 / τ + 2 / Real.sqrt ((q : ℝ) * τ)) =
      (N : ℝ) * Real.log N ^ 13 * (1 / τ) +
        (N : ℝ) * Real.log N ^ 13 * (2 / Real.sqrt ((q : ℝ) * τ)) := by ring
  rw [hsplit]
  have hKa : B * Cc ≤ B * Cc + 2 * B * X + 2 * B + Cc := by nlinarith
  have hKb : 2 * B * X + 2 * B ≤ B * Cc + 2 * B * X + 2 * B + Cc := by nlinarith
  have hKc : Cc ≤ B * Cc + 2 * B * X + 2 * B + Cc := by nlinarith
  have hK0 : 0 ≤ B * Cc + 2 * B * X + 2 * B + Cc := by positivity
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · -- the unit modulus: the full mean square of the prime series
    have hq : q = 1 := by omega
    have hSc : Continuous (fun α : ℝ => ‖primeFourier111 N α‖ ^ 2) :=
      (continuous_prime_fourier111 N hN1).norm.pow 2
    have h01 : ∫ z in (0 : ℝ)..1, ‖primeFourier111 N z‖ ^ 2 ≤
        Cc * (N : ℝ) / Real.log N := by
      have h := hfull 1
      simp_rw [principal_unit520] at h
      exact h
    have hmass : (∫ α in arcSystem111 q τ ∩ Set.Icc 0 1, ‖primeFourier111 N α‖ ^ 2) ≤
        Cc * (N : ℝ) / Real.log N := by
      calc
        _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeFourier111 N α‖ ^ 2 :=
          setIntegral_mono_set hSc.integrableOn_Icc
            (Filter.Eventually.of_forall (fun α => sq_nonneg ‖primeFourier111 N α‖))
            (Set.inter_subset_right).eventuallyLE
        _ = ∫ z in (0 : ℝ)..1, ‖primeFourier111 N z‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
        _ ≤ _ := h01
    have hφ : ((q.totient : ℕ) : ℝ) = 1 := by rw [hq]; simp
    have hT1 : Cc * (N : ℝ) / Real.log N = Cc * ((N : ℝ) / q.totient / Real.log N) +
        0 * ((N : ℝ) * Real.log N ^ 13 * (1 / τ)) := by
      rw [hφ]; ring
    rw [hT1] at hmass
    exact hmass.trans (absorb_three_sweepB1129 _ _ _ _ _ _ hT hU hV hKc hK0 hK0)
  · haveI : NeZero q := ⟨by omega⟩
    have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    set R : ℝ := (q : ℝ) * τ / 2 with hRdef
    have hRpos : 0 < R := by positivity
    have hR1 : 1 ≤ R := by
      rw [hRdef]
      nlinarith
    have hR2 : R ≤ (N : ℝ) ^ (2 / 7 : ℝ) := by
      have hh := (qtau_range1622 N q hN1 (by omega) hqτ).2
      have hpos : 0 ≤ (q : ℝ) * τ := by positivity
      rw [hRdef]
      linarith
    have hr : 2 / ((q : ℝ) * τ) = 1 / R := by
      rw [hRdef]
      field_simp
    have hr12 : 1 / R ≤ 1 / 2 := by
      rw [← hr]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hprinN : (∫ z in -(1 / R)..(1 / R),
        ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
        Cc * (N : ℝ) / Real.log N :=
      (principal_local_le_full_sweepB1129 N q hN1 (1 / R) (by positivity) hr12).trans
        (hfull q)
    have hnon : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
          X * (N : ℝ) / R * Real.log N ^ 13 := by
      intro χ hχ
      exact hmel N hxN q (by omega) hqτ χ (Finset.mem_filter.mp hχ).2 R hR1 hR2
    have hsum : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
        (q.totient : ℝ) * (X * (N : ℝ) / R * Real.log N ^ 13) := by
      have hcard : ((Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) ≤ q.totient := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q))
          (fun χ => χ ≠ 1)
        have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        exact_mod_cast h2 ▸ h1
      calc _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            (X * (N : ℝ) / R * Real.log N ^ 13) := Finset.sum_le_sum hnon
        _ = _ := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    have hmain := hchar N q τ hN1 hq2 hτ4
    rw [hr] at hmain
    have hlogq : Real.log q ≤ Real.log N := by
      apply Real.log_le_log hqpos
      have : τ ≤ N := by
        have h := Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num : (1 / 7 : ℝ) ≤ 1)
        rw [Real.rpow_one] at h
        exact h
      linarith
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    have term1 : B / (q.totient : ℝ) *
        (∫ z in -(1 / R)..(1 / R),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
        B * Cc * ((N : ℝ) / q.totient / Real.log N) := by
      have h0 : 0 ≤ B / (q.totient : ℝ) := by positivity
      calc _ ≤ B / (q.totient : ℝ) * (Cc * (N : ℝ) / Real.log N) :=
            mul_le_mul_of_nonneg_left hprinN h0
        _ = _ := by ring
    have term2 : B / (q.totient : ℝ) * ((q : ℝ) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
        2 * B * X * ((N : ℝ) * Real.log N ^ 13 * (1 / τ)) := by
      have h0 : 0 ≤ B / (q.totient : ℝ) * (q : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsum h0
      have h2 : B / (q.totient : ℝ) * (q : ℝ) * ((q.totient : ℝ) * (X * (N : ℝ) / R *
          Real.log N ^ 13)) = 2 * B * X * (τ⁻¹ * (N : ℝ) * Real.log N ^ 13) := by
        rw [hRdef]
        field_simp
      calc _ = B / (q.totient : ℝ) * (q : ℝ) * (∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) := by ring
        _ ≤ _ := h1
        _ = _ := h2
        _ = _ := by ring
    have term3 : B * (q.totient : ℝ) * (1 / R) * Real.log q ^ 2 ≤
        2 * B * ((N : ℝ) * Real.log N ^ 13 * (1 / τ)) := by
      have htle : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
      have h1 : (q.totient : ℝ) * (1 / R) ≤ 2 * (1 / τ) := by
        rw [hRdef]
        have e1 : (q.totient : ℝ) * (1 / ((q : ℝ) * τ / 2)) =
            (q.totient : ℝ) * 2 / ((q : ℝ) * τ) := by
          field_simp
        have e2 : 2 * (1 / τ) * ((q : ℝ) * τ) = 2 * (q : ℝ) := by
          field_simp
        rw [e1, div_le_iff₀ (by positivity), e2]
        linarith
      have h2 : Real.log q ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogq0 hlogq 2
      have h3 : Real.log N ^ 2 ≤ (N : ℝ) * Real.log N ^ 13 :=
        (pow_le_pow_right₀ hl1 (by norm_num)).trans
          (le_mul_of_one_le_left (by positivity) hN1r)
      have h4 : Real.log q ^ 2 ≤ (N : ℝ) * Real.log N ^ 13 := h2.trans h3
      have h5 : 0 ≤ Real.log q ^ 2 := by positivity
      have h6 : 0 ≤ 2 * (1 / τ) := by positivity
      calc _ = B * ((q.totient : ℝ) * (1 / R) * Real.log q ^ 2) := by ring
        _ ≤ B * (2 * (1 / τ) * ((N : ℝ) * Real.log N ^ 13)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h4 h5 h6) hB.le
        _ = _ := by ring
    calc _ ≤ _ := hmain
      _ = B / (q.totient : ℝ) * (∫ z in -(1 / R)..(1 / R),
            ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) +
          B / (q.totient : ℝ) * ((q : ℝ) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) +
          B * (q.totient : ℝ) * (1 / R) * Real.log q ^ 2 := by ring
      _ ≤ B * Cc * ((N : ℝ) / q.totient / Real.log N) +
          2 * B * X * ((N : ℝ) * Real.log N ^ 13 * (1 / τ)) +
          2 * B * ((N : ℝ) * Real.log N ^ 13 * (1 / τ)) :=
        add_le_add (add_le_add term1 term2) term3
      _ = B * Cc * ((N : ℝ) / q.totient / Real.log N) +
          (2 * B * X + 2 * B) * ((N : ℝ) * Real.log N ^ 13 * (1 / τ)) := by ring
      _ ≤ _ := absorb_three_sweepB1129 _ _ _ _ _ _ hT hU hV hKa hKb hK0

/-- The twin carries the exact type of the leaf, read by type_of%. -/
example : type_of% @doubled_system_expansion435 :=
  @doubled_system_expansion435_twin_sweepB1129

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.principal_local_le_full_sweepB1129
#print axioms LeanLab.Linnik1951.absorb_three_sweepB1129
#print axioms LeanLab.Linnik1951.doubled_system_expansion435_twin_sweepB1129
